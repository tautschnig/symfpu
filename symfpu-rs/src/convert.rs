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
pub fn round_to_integral<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, input: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    // If exponent >= packed_sig_width, already integral
    let exp = input.get_exponent();
    let exp_width = exp.width();
    let packed_sig_w = B::SBV::from_val(exp_width, fmt.packed_significand_width());
    let is_integral = exp.ge(&packed_sig_w);
    let is_special = input.get_nan().or(&input.get_inf().or(input.get_zero()));
    let is_id = is_integral.or(&is_special);

    // Otherwise round
    let rounded = rounder::<B>(fmt, rm, input);
    ite_unpacked::<B>(&is_id, input, &rounded)
}
