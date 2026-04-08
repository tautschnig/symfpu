//! Addition of arbitrary precision floats.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::sign::negate;
use crate::rounder::rounder;
use std::ops::Not;

/// Addition special cases with separate leftID for the identity case.
/// Used by FMA where the identity value (when addArg is zero) is the
/// rounded multiply result, not the raw arithmetic result.
pub fn add_special_cases_with_id<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, left_id: &UnpackedFloat<B>,
    right: &UnpackedFloat<B>,
    addition_result: &UnpackedFloat<B>, is_add: &B::Prop,
) -> UnpackedFloat<B> {
    let either_nan = left.get_nan().or(right.get_nan());
    let both_inf = left.get_inf().and(right.get_inf());
    let signs_match = left.get_sign().eq(right.get_sign());
    let compatible_signs = is_add.xor(&signs_match.clone().not());
    let gen_nan = either_nan.or(&both_inf.and(&compatible_signs.clone().not()));

    let gen_inf = (both_inf.and(&compatible_signs))
        .or(&left.get_inf().and(&right.get_inf().clone().not()))
        .or(&left.get_inf().clone().not().and(right.get_inf()));
    let sign_of_inf = B::ite_prop(
        left.get_inf(), left.get_sign(),
        &is_add.xor(&right.get_sign().clone().not()));

    let flip_right_sign = is_add.clone().not().xor(right.get_sign());
    let sign_of_zero = B::ite_prop(
        &B::Prop::new(*rm == RoundingMode::RTN),
        &left.get_sign().or(&flip_right_sign),
        &left.get_sign().and(&flip_right_sign));

    let id_left = left.get_zero().clone().not().and(right.get_zero());
    let id_right = left.get_zero().and(&right.get_zero().clone().not());
    let both_zero = left.get_zero().and(right.get_zero());

    let negated_right = crate::sign::negate::<B>(fmt, right);
    let right_result = ite_unpacked::<B>(is_add, right, &negated_right);

    let inner = ite_unpacked::<B>(
        &gen_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &gen_inf, &UnpackedFloat::make_inf(fmt, sign_of_inf),
            &ite_unpacked::<B>(
                &both_zero, &UnpackedFloat::make_zero(fmt, sign_of_zero),
                addition_result,
            ),
        ),
    );
    // Key difference from add_special_cases: use left_id for the identity case
    let with_id_left = ite_unpacked::<B>(&id_left, left_id, &inner);
    ite_unpacked::<B>(&id_right, &right_result, &with_id_left)
}

fn add_special_cases<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    addition_result: &UnpackedFloat<B>, is_add: &B::Prop,
) -> UnpackedFloat<B> {
    let either_nan = left.get_nan().or(right.get_nan());
    let both_inf = left.get_inf().and(right.get_inf());
    let signs_match = left.get_sign().eq(right.get_sign());
    let compatible_signs = is_add.xor(&signs_match.clone().not());
    let gen_nan = either_nan.or(&both_inf.and(&compatible_signs.clone().not()));

    let gen_inf = (both_inf.and(&compatible_signs))
        .or(&left.get_inf().and(&right.get_inf().clone().not()))
        .or(&left.get_inf().clone().not().and(right.get_inf()));
    let sign_of_inf = B::ite_prop(
        left.get_inf(), left.get_sign(),
        &is_add.xor(&right.get_sign().clone().not()));

    let flip_right_sign = is_add.clone().not().xor(right.get_sign());
    let sign_of_zero = B::ite_prop(
        &B::Prop::new(*rm == RoundingMode::RTN),
        &left.get_sign().or(&flip_right_sign),
        &left.get_sign().and(&flip_right_sign));

    let id_left = left.get_zero().clone().not().and(right.get_zero());
    let id_right = left.get_zero().and(&right.get_zero().clone().not());
    let both_zero = left.get_zero().and(right.get_zero());

    let negated_right = negate::<B>(fmt, right);
    let right_result = ite_unpacked::<B>(is_add, right, &negated_right);

    // Build from inside out (symfpu's trick for better ITE compaction)
    let inner = ite_unpacked::<B>(
        &gen_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &gen_inf, &UnpackedFloat::make_inf(fmt, sign_of_inf),
            &ite_unpacked::<B>(
                &both_zero, &UnpackedFloat::make_zero(fmt, sign_of_zero),
                addition_result,
            ),
        ),
    );
    let with_id_left = ite_unpacked::<B>(&id_left, left, &inner);
    ite_unpacked::<B>(&id_right, &right_result, &with_id_left)
}

/// The main addition algorithm (single-path).
pub fn arithmetic_add<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    is_add: &B::Prop,
) -> UnpackedFloat<B> {
    let effective_add = left.get_sign().xor(right.get_sign()).xor(is_add);

    let exp_width = left.get_exponent().width() + 1;
    let sig_width = left.get_significand().width();

    // Exponent comparison
    let exp_diff = expanding_subtract::<B>(left.get_exponent(), right.get_exponent());
    let ed_width = exp_diff.width();
    let sign_bit = exp_diff.to_unsigned().extract(ed_width - 1, ed_width - 1).is_all_ones();
    let left_is_max = sign_bit.clone().not();

    let max_exp = B::ite_sbv(&left_is_max, &left.get_exponent().extend(1), &right.get_exponent().extend(1));
    let abs_exp_diff = B::ite_sbv(&left_is_max, &exp_diff.clone(), &exp_diff.modular_negate());

    // Ordering
    let diff_is_zero = abs_exp_diff.eq_bv(&B::SBV::zero(ed_width));
    let left_larger = left_is_max.and(
        &B::ite_prop(&diff_is_zero.clone().not(), &B::Prop::new(true),
            &left.get_significand().ge(right.get_significand())));

    // Extend significands: +1 for carry, +2 for guard and sticky
    let lsig = B::ite_ubv(&left_larger, left.get_significand(), right.get_significand())
        .extend(1).append(&B::UBV::zero(2));
    let ssig = B::ite_ubv(&left_larger, right.get_significand(), left.get_significand())
        .extend(1).append(&B::UBV::zero(2));

    let result_sign = B::ite_prop(&left_larger, left.get_sign(),
        &is_add.clone().not().xor(right.get_sign()));

    // Negate smaller if effective subtract
    let negated_smaller = conditional_negate::<B>(&effective_add.clone().not(), &ssig);

    // Shift
    let shift_amount = abs_exp_diff.to_unsigned().resize(negated_smaller.width());
    let shifted = sticky_right_shift::<B>(&negated_smaller, &shift_amount);

    let diff_gt_prec_plus_one = B::SBV::from_val(ed_width, sig_width as u64 + 1).lt(&abs_exp_diff);
    let diff_gt_prec = B::SBV::from_val(ed_width, sig_width as u64).lt(&abs_exp_diff);

    let negated_aligned = B::ite_ubv(&diff_gt_prec_plus_one,
        &B::ite_ubv(&effective_add, &B::UBV::zero(negated_smaller.width()),
            &(!B::UBV::zero(negated_smaller.width()))),
        &shifted.sign_extended_result);
    let shifted_sticky = B::ite_ubv(&diff_gt_prec,
        &B::UBV::one(negated_smaller.width()),
        &shifted.sticky_bit);

    // Sum
    let sum = lsig.modular_add(&negated_aligned);
    let sum_width = sum.width();
    let top_bit = sum.extract(sum_width - 1, sum_width - 1);
    let aligned_bit = sum.extract(sum_width - 2, sum_width - 2);
    let lower_bit = sum.extract(sum_width - 3, sum_width - 3);

    let overflow = top_bit.is_all_zeros().not();
    let cancel = top_bit.is_all_zeros().and(&aligned_bit.is_all_zeros());
    let minor_cancel = cancel.and(&lower_bit.is_all_ones());
    let major_cancel = cancel.and(&lower_bit.is_all_zeros());
    let full_cancel = major_cancel.and(&sum.is_all_zeros());

    let aligned_sum = conditional_left_shift_one::<B>(&minor_cancel,
        &conditional_right_shift_one::<B>(&overflow, &sum));

    let exp_correction = B::ite_sbv(&minor_cancel,
        &(-B::SBV::one(exp_width)),
        &B::ite_sbv(&overflow, &B::SBV::one(exp_width), &B::SBV::zero(exp_width)));
    let corrected_exp = max_exp + exp_correction;

    let sticky_is_zero = diff_is_zero.or(&B::SBV::one(ed_width).eq_bv(&abs_exp_diff));
    let sticky = B::ite_ubv(
        &sticky_is_zero.or(&major_cancel),
        &B::UBV::zero(aligned_sum.width()),
        &(shifted_sticky | B::ite_ubv(&overflow.clone().not(),
            &B::UBV::zero(1), &sum.extract(0, 0)).extend(aligned_sum.width() - 1)));

    let sum_result = UnpackedFloat::new(
        result_sign, corrected_exp, (aligned_sum | sticky).contract(1));

    // Handle cancellation
    let ext_fmt = FPFormat::new(fmt.exponent_width() + 1, fmt.significand_width() + 2);
    ite_unpacked::<B>(
        &full_cancel,
        &UnpackedFloat::make_zero(&ext_fmt, B::Prop::new(*rm == RoundingMode::RTN)),
        &ite_unpacked::<B>(&major_cancel, &sum_result.normalise_up(), &sum_result),
    )
}

pub fn add<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    is_add: &B::Prop,
) -> UnpackedFloat<B> {
    let addition_result = arithmetic_add::<B>(fmt, rm, left, right, is_add);
    let rounded = rounder::<B>(fmt, rm, &addition_result);
    add_special_cases::<B>(fmt, rm, left, right, &rounded, is_add)
}
