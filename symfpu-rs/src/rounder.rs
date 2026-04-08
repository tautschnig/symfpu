//! Rounding arbitrary-length unpacked floats to their correct length.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use std::ops::Not;

/// Rounding decision: should we round up?
pub fn rounding_decision<B: Backend>(
    rm: &RoundingMode, sign: &B::Prop, sig_even: &B::Prop,
    guard: &B::Prop, sticky: &B::Prop, known_round_down: &B::Prop,
) -> B::Prop {
    let rne = B::Prop::new(*rm == RoundingMode::RNE)
        .and(&guard.and(&sticky.or(&sig_even.clone().not())));
    let rna = B::Prop::new(*rm == RoundingMode::RNA).and(guard);
    let rtp = B::Prop::new(*rm == RoundingMode::RTP)
        .and(&sign.clone().not().and(&guard.or(sticky)));
    let rtn = B::Prop::new(*rm == RoundingMode::RTN)
        .and(&sign.and(&guard.or(sticky)));
    known_round_down.clone().not().and(&rne.or(&rna).or(&rtp).or(&rtn))
}

/// Rounder special cases: handle overflow and underflow.
fn rounder_special_cases<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, rounded: &UnpackedFloat<B>,
    overflow: &B::Prop, underflow: &B::Prop, is_zero: &B::Prop,
) -> UnpackedFloat<B> {
    let sig_w = UnpackedFloat::<B>::significand_width(fmt);

    let return_inf = B::Prop::new(
        *rm == RoundingMode::RNE || *rm == RoundingMode::RNA
    ).or(&B::Prop::new(*rm == RoundingMode::RTP).and(&rounded.get_sign().clone().not()))
     .or(&B::Prop::new(*rm == RoundingMode::RTN).and(rounded.get_sign()));

    let return_zero = B::Prop::new(
        *rm == RoundingMode::RNE || *rm == RoundingMode::RNA || *rm == RoundingMode::RTZ
    ).or(&B::Prop::new(*rm == RoundingMode::RTP).and(rounded.get_sign()))
     .or(&B::Prop::new(*rm == RoundingMode::RTN).and(&rounded.get_sign().clone().not()));

    let inf = UnpackedFloat::make_inf(fmt, rounded.get_sign().clone());
    let max_val = UnpackedFloat::new(
        rounded.get_sign().clone(),
        UnpackedFloat::<B>::max_normal_exponent(fmt),
        B::UBV::all_ones(sig_w),
    );
    let min_val = UnpackedFloat::new(
        rounded.get_sign().clone(),
        UnpackedFloat::<B>::min_subnormal_exponent(fmt),
        UnpackedFloat::<B>::leading_one(sig_w),
    );
    let zero = UnpackedFloat::make_zero(fmt, rounded.get_sign().clone());

    ite_unpacked::<B>(
        is_zero, &zero,
        &ite_unpacked::<B>(
            underflow,
            &ite_unpacked::<B>(&return_zero, &zero, &min_val),
            &ite_unpacked::<B>(
                overflow,
                &ite_unpacked::<B>(&return_inf, &inf, &max_val),
                rounded,
            ),
        ),
    )
}

/// The main rounder. Rounds an extended-precision unpacked float to the target format.
pub fn rounder<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, uf: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let psig = uf.get_significand();
    let sig_width = psig.width();
    let sig = psig.clone() | UnpackedFloat::<B>::leading_one(sig_width);

    let target_sig_width = UnpackedFloat::<B>::significand_width(fmt);
    let exp = uf.get_exponent();
    let exp_width = exp.width();
    let target_exp_width = UnpackedFloat::<B>::exponent_width(fmt);

    // Early overflow/underflow detection
    let exp_ext = exp_width - target_exp_width;
    let early_overflow = exp.gt(
        &UnpackedFloat::<B>::max_normal_exponent(fmt).extend(exp_ext));
    let early_underflow = exp.lt(
        &UnpackedFloat::<B>::min_subnormal_exponent(fmt).extend(exp_ext).decrement());

    // Normal or subnormal rounding?
    let normal_rounding = exp.ge(
        &UnpackedFloat::<B>::min_normal_exponent(fmt).extend(exp_ext));

    // Extract significand for rounding
    let extracted_sig = sig.extract(sig_width - 1, sig_width - target_sig_width).extend(1);

    // Normal guard and sticky bits
    let guard_pos = sig_width - (target_sig_width + 1);
    let guard_bit = sig.extract(guard_pos, guard_pos).is_all_ones();
    let sticky_bit = sig.extract(guard_pos - 1, 0).is_all_zeros().not();

    // Subnormal handling
    let subnormal_amount = expanding_subtract::<B>(
        &UnpackedFloat::<B>::min_normal_exponent(fmt).match_width(exp), exp);
    let sa_width = subnormal_amount.width();
    let extracted_sig_width = extracted_sig.width();
    let subnormal_shift = if extracted_sig_width >= sa_width + 1 {
        subnormal_amount.to_unsigned().match_width(&extracted_sig)
    } else {
        subnormal_amount.to_unsigned().extract(extracted_sig_width - 1, 0)
    };

    let subnormal_mask = order_encode::<B>(&subnormal_shift);
    let subnormal_sticky_mask = subnormal_mask.clone()
        >> B::UBV::one(target_sig_width + 1);

    let subnormal_masked_sig = extracted_sig.clone() & (!subnormal_mask.clone());
    let subnormal_mask_removed = extracted_sig.clone() & subnormal_mask.clone();

    let subnormal_guard = (subnormal_mask_removed.clone()
        & (!subnormal_sticky_mask.clone())).is_all_zeros().not();
    let subnormal_sticky = guard_bit.clone().or(&sticky_bit.clone()).or(
        &(subnormal_mask_removed & subnormal_sticky_mask).is_all_zeros().not());

    let subnormal_increment = (subnormal_mask.clone()
        .modular_left_shift(&B::UBV::one(target_sig_width + 1)))
        & (!subnormal_mask);

    // Choose guard/sticky based on normal vs subnormal
    let chosen_guard = B::ite_prop(&normal_rounding, &guard_bit, &subnormal_guard);
    let chosen_sticky = B::ite_prop(&normal_rounding, &sticky_bit, &subnormal_sticky);
    let sig_even = B::ite_prop(
        &normal_rounding,
        &extracted_sig.extract(0, 0).is_all_zeros(),
        &(extracted_sig.clone() & subnormal_increment.clone()).is_all_zeros(),
    );

    let round_up = rounding_decision::<B>(
        rm, uf.get_sign(), &sig_even, &chosen_guard, &chosen_sticky,
        &B::Prop::new(false),
    );

    // Perform rounding
    let leading_one = UnpackedFloat::<B>::leading_one(target_sig_width);
    let normal_round_amount = B::UBV::from_prop(&round_up).match_width(&extracted_sig);
    let sub_round_mask = B::UBV::from_prop(&round_up)
        .append(&B::UBV::zero(target_sig_width))
        .sign_extend_right_shift(&B::UBV::from_val(target_sig_width + 1, target_sig_width));
    let sub_round_amount = sub_round_mask & subnormal_increment;

    let raw_rounded = B::ite_ubv(&normal_rounding, &extracted_sig, &subnormal_masked_sig)
        + B::ite_ubv(&normal_rounding, &normal_round_amount, &sub_round_amount);

    let sig_overflow = raw_rounded.extract(target_sig_width, target_sig_width).is_all_ones();
    let extracted_rounded = raw_rounded.extract(target_sig_width - 1, 0);
    let rounded_sig = extracted_rounded | leading_one;

    // Exponent correction
    let extended_exp = exp.extend(1);
    let inc_exp_needed = round_up.and(&sig_overflow);
    let corrected_exp = conditional_increment::<B>(&inc_exp_needed, &extended_exp);

    let max_normal = UnpackedFloat::<B>::max_normal_exponent(fmt).match_width(&corrected_exp);
    let min_sub = UnpackedFloat::<B>::min_subnormal_exponent(fmt).match_width(&corrected_exp);
    let collared_exp = collar::<B>(&corrected_exp, &min_sub, &max_normal);
    let current_exp_width = collared_exp.width();
    let rounded_exp = collared_exp.contract(current_exp_width - target_exp_width);

    // Overflow/underflow
    let pot_late_overflow = exp.eq_bv(
        &UnpackedFloat::<B>::max_normal_exponent(fmt).extend(exp_ext));
    let pot_late_underflow = exp.eq_bv(
        &UnpackedFloat::<B>::min_subnormal_exponent(fmt).extend(exp_ext).decrement());

    let late_overflow = early_overflow.clone().not().and(&pot_late_overflow.and(&inc_exp_needed));
    let late_underflow = early_underflow.clone().not().and(&pot_late_underflow.and(&inc_exp_needed.not()));

    let overflow = B::ite_prop(&late_overflow, &B::Prop::new(true), &early_overflow);
    let underflow = B::ite_prop(&late_underflow, &B::Prop::new(true), &early_underflow);

    let rounded_result = UnpackedFloat::new(uf.get_sign().clone(), rounded_exp, rounded_sig);
    rounder_special_cases::<B>(fmt, rm, &rounded_result, &overflow, &underflow, uf.get_zero())
}

/// Result of rounding a significand.
pub struct SignificandRounderResult<B: Backend> {
    pub significand: B::UBV,
    pub increment_exponent: B::Prop,
}

/// Variable-position rounding (used by roundToIntegral).
pub fn variable_position_round<B: Backend>(
    rm: &RoundingMode, sign: &B::Prop, significand: &B::UBV,
    round_position: &B::UBV, known_leading_one: &B::Prop, known_round_down: &B::Prop,
) -> SignificandRounderResult<B> {
    let sig_width = significand.width();

    // Expand: overflow bit at MSB, guard and sticky at LSB
    let expanded = significand.extend(2).append(&B::UBV::zero(2));
    let esig_width = expanded.width();

    // Locate increment, guard, sticky positions
    let inc_loc = B::UBV::from_val(esig_width, 4) << round_position.match_width(&expanded);
    let guard_loc = inc_loc.clone() >> B::UBV::one(esig_width);
    let sticky_locs = guard_loc.clone().modular_decrement();

    let sig_even = (inc_loc.clone() & expanded.clone()).is_all_zeros();
    let guard = (guard_loc & expanded.clone()).is_all_zeros().not();
    let sticky = (sticky_locs.clone() & expanded.clone()).is_all_zeros().not();

    let round_up = rounding_decision::<B>(rm, sign, &sig_even, &guard, &sticky, known_round_down);

    // Increment
    let rounded = expanded.clone() + B::ite_ubv(&round_up, &inc_loc.clone(), &B::UBV::zero(esig_width));

    // Mask out rounded bits
    let mask = !(sticky_locs << B::UBV::one(esig_width));
    let masked = rounded.clone() & mask;

    let round_up_from_sticky = rounded.extract(esig_width - 1, esig_width - 1);
    let overflow_bit = rounded.extract(esig_width - 2, esig_width - 2);
    let mask_trigger = (round_up_from_sticky | overflow_bit) & B::UBV::from_prop(&round_up);
    let carry_up = (mask_trigger.clone() | B::UBV::from_prop(known_leading_one))
        .append(&B::UBV::zero(sig_width - 1));

    SignificandRounderResult {
        significand: masked.extract(sig_width + 1, 2) | carry_up,
        increment_exponent: mask_trigger.is_all_ones(),
    }
}
