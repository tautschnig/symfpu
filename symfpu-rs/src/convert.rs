//! Conversions between floating-point formats and bit-vectors.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::rounder::rounder;
use std::ops::Not;

/// Convert float from one format to another.
pub fn convert_float_to_float<B: Backend>(
    src_fmt: &FPFormat, dst_fmt: &FPFormat, rm: &RoundingMode,
    input: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let exp_inc = UnpackedFloat::<B>::exponent_width(dst_fmt)
        >= UnpackedFloat::<B>::exponent_width(src_fmt);
    let sig_inc = UnpackedFloat::<B>::significand_width(dst_fmt)
        >= UnpackedFloat::<B>::significand_width(src_fmt);

    let exp_ext = if exp_inc {
        UnpackedFloat::<B>::exponent_width(dst_fmt) - UnpackedFloat::<B>::exponent_width(src_fmt)
    } else { 0 };
    let sig_ext = if sig_inc {
        UnpackedFloat::<B>::significand_width(dst_fmt) - UnpackedFloat::<B>::significand_width(src_fmt)
    } else { 0 };

    let extended = input.extend(exp_ext, sig_ext);

    if exp_inc && sig_inc {
        extended
    } else {
        let rounded = rounder::<B>(dst_fmt, rm, &extended);
        ite_unpacked::<B>(
            input.get_nan(), &UnpackedFloat::make_nan(dst_fmt),
            &ite_unpacked::<B>(
                input.get_inf(), &UnpackedFloat::make_inf(dst_fmt, input.get_sign().clone()),
                &ite_unpacked::<B>(
                    input.get_zero(), &UnpackedFloat::make_zero(dst_fmt, input.get_sign().clone()),
                    &rounded,
                ),
            ),
        )
    }
}

/// Round to integral value.
/// Uses variable-position rounding at the integer boundary.
pub fn round_to_integral<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, input: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    use crate::operations::*;
    use crate::rounder::rounding_decision;
    use std::ops::Not;

    let exp = input.get_exponent();
    let exp_width = exp.width();
    let sig = input.get_significand();
    let sig_width = sig.width();

    let packed_sig_w = B::SBV::from_val(exp_width, fmt.packed_significand_width());
    let unpacked_sig_w = B::SBV::from_val(exp_width, fmt.significand_width());

    let is_integral = exp.ge(&packed_sig_w);
    let is_special = input.get_nan().or(&input.get_inf().or(input.get_zero()));
    let is_id = is_integral.or(&is_special);

    // Compute rounding position: packedSigWidth - exponent, collared to [0, sigWidth+1]
    let initial_rp = expanding_subtract::<B>(&packed_sig_w, exp);
    let collared_rp = collar::<B>(
        &initial_rp,
        &B::SBV::zero(exp_width + 1),
        &unpacked_sig_w.extend(1).increment(),
    );

    // Variable-position round
    let rp_unsigned = if sig_width >= exp_width + 1 {
        collared_rp.to_unsigned().match_width(sig)
    } else {
        collared_rp.to_unsigned().extract(sig_width - 1, 0)
    };

    // Compute increment location, guard, sticky at the rounding position
    let expanded_sig = sig.extend(2).append(&B::UBV::zero(2));
    let esig_width = expanded_sig.width();
    let rp_wide = rp_unsigned.match_width(&expanded_sig);

    let inc_loc = B::UBV::from_val(esig_width, 4) << rp_wide.clone(); // 1 << (rp + 2)
    let guard_loc = inc_loc.clone() >> B::UBV::one(esig_width);
    let sticky_locs_val = guard_loc.clone().modular_decrement();

    let sig_even = (inc_loc.clone() & expanded_sig.clone()).is_all_zeros();
    let guard = (guard_loc & expanded_sig.clone()).is_all_zeros().not();
    let sticky = (sticky_locs_val.clone() & expanded_sig.clone()).is_all_zeros().not();

    let round_up = rounding_decision::<B>(rm, input.get_sign(), &sig_even, &guard, &sticky, &is_id);

    // Increment and mask
    let rounded_sig = expanded_sig.clone() + B::ite_ubv(&round_up, &inc_loc.clone(), &B::UBV::zero(esig_width));
    let mask = !(sticky_locs_val.clone() << B::UBV::one(esig_width));
    let masked = rounded_sig & mask;

    // Check for overflow (carry into next bit)
    let overflow_bit = masked.extract(esig_width - 1, esig_width - 1);
    let carry_mask = (overflow_bit.clone() | B::UBV::from_prop(&B::Prop::new(false)))
        .append(&B::UBV::zero(sig_width - 1));

    let result_sig = masked.extract(sig_width + 1, 2) | carry_mask;
    let inc_exp = overflow_bit.is_all_ones();

    let result_exp = conditional_increment::<B>(&inc_exp, exp);
    let result_exp_clamped = max_sbv::<B>(&result_exp, &B::SBV::zero(exp_width));

    let reconstructed = UnpackedFloat::new(input.get_sign().clone(), result_exp_clamped, result_sig.clone());

    ite_unpacked::<B>(
        &is_id, input,
        &ite_unpacked::<B>(
            &result_sig.is_all_zeros(),
            &UnpackedFloat::make_zero(fmt, input.get_sign().clone()),
            &reconstructed,
        ),
    )
}
