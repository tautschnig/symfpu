//! IEEE 754 remainder: rem(x, y) = x - n*y where n = roundTiesToEven(x/y).

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::add::add;
use crate::sign::negate;
use crate::rounder::rounding_decision;
use std::ops::Not;

fn add_remainder_special_cases<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    result: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let either_nan = left.get_nan().or(right.get_nan());
    let gen_nan = left.get_inf().or(right.get_zero());
    let is_nan = either_nan.or(&gen_nan);
    let pass_through = (left.get_inf().clone().not().and(&left.get_nan().clone().not()).and(right.get_inf()))
        .or(left.get_zero());

    ite_unpacked::<B>(
        &is_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(&pass_through, left, result),
    )
}

pub fn remainder<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let rm = RoundingMode::RNE;
    let remainder_sign = left.get_sign().clone();

    let exp_diff = expanding_subtract::<B>(left.get_exponent(), right.get_exponent());
    let ed_width = exp_diff.width();

    let lsig = left.get_significand().extend(1);
    let rsig = right.get_significand().extend(1);

    // Iterative division
    let first = divide_step::<B>(&lsig, &rsig).result;
    let mut running = first;

    let max_normal_exp = (1u64 << (fmt.exponent_width() - 1)) - 1;
    let min_sub_exp = max_normal_exp + (fmt.significand_width() - 2);
    let max_diff = max_normal_exp + min_sub_exp; // maximumExponentDifference
    for i in (1..max_diff).rev() {
        let need_prev = exp_diff.gt(&B::SBV::from_val(ed_width, i));
        let r = B::ite_ubv(&need_prev, &running, &lsig);
        running = divide_step::<B>(&r, &rsig).result;
    }

    // Final steps for quotient bit and guard
    let lsb_active = exp_diff.gt(&(-B::SBV::one(ed_width)));
    let need_prev = exp_diff.gt(&B::SBV::zero(ed_width));
    let r0 = B::ite_ubv(&need_prev, &running, &lsig);
    let dsr = divide_step::<B>(&r0, &rsig);
    let int_even = lsb_active.clone().not().or(&dsr.remainder_bit.clone().not());

    let guard_active = exp_diff.gt(&(-B::SBV::from_val(ed_width, 2)));
    let rm1 = B::ite_ubv(&lsb_active, &dsr.result, &lsig);
    let dsrg = divide_step::<B>(&rm1, &rsig);
    let guard_bit = guard_active.and(&dsrg.remainder_bit);
    let sticky_bit = B::ite_ubv(&guard_active, &dsrg.result, &lsig).is_all_zeros().not();

    // Reconstruct
    let reconstruct = UnpackedFloat::new(
        remainder_sign.clone(),
        right.get_exponent().clone(),
        dsr.result.extract(lsig.width() - 1, 1),
    );

    let candidate = ite_unpacked::<B>(
        &lsb_active,
        &reconstruct.normalise_up_detect_zero(fmt),
        left,
    );

    // Bonus subtract from rounding
    let bonus = rounding_decision::<B>(
        &rm, &remainder_sign, &int_even, &guard_bit, &sticky_bit, &B::Prop::new(false));
    let sign_corrected_right = UnpackedFloat::new_full(
        right.nan.clone(), right.inf.clone(), right.zero.clone(),
        left.get_sign().clone(), right.get_exponent().clone(), right.get_significand().clone(),
    );
    let remainder_result = ite_unpacked::<B>(
        &bonus,
        &add::<B>(fmt, &rm, &candidate, &sign_corrected_right, &B::Prop::new(false)),
        &candidate,
    );

    add_remainder_special_cases::<B>(fmt, left, right, &remainder_result)
}
