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
/// Faithful transcription of C++ roundToIntegral.
pub fn round_to_integral<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, input: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    use crate::operations::*;
    use crate::rounder::variable_position_round;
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

    // Compute rounding position
    let initial_rp = expanding_subtract::<B>(&packed_sig_w, exp);
    let collared_rp = collar::<B>(
        &initial_rp,
        &B::SBV::zero(exp_width + 1),
        &unpacked_sig_w.extend(1).increment(),
    );

    let rp_unsigned = if sig_width >= exp_width + 1 {
        collared_rp.to_unsigned().match_width(sig)
    } else {
        collared_rp.to_unsigned().extract(sig_width - 1, 0)
    };

    // Variable-position round
    let rounded = variable_position_round::<B>(
        rm, input.get_sign(), sig, &rp_unsigned,
        &B::Prop::new(false), &is_id);

    // Reconstruct
    let result_exp = max_sbv::<B>(
        &conditional_increment::<B>(&rounded.increment_exponent, exp),
        &B::SBV::zero(exp_width));

    let reconstructed = UnpackedFloat::new(
        input.get_sign().clone(), result_exp, rounded.significand.clone());

    ite_unpacked::<B>(
        &is_id, input,
        &ite_unpacked::<B>(
            &rounded.significand.is_all_zeros(),
            &UnpackedFloat::make_zero(fmt, input.get_sign().clone()),
            &reconstructed,
        ),
    )
}
