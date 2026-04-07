//! Fused multiply-add: fma(rm, a, b, c) = round(a * b + c)

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::multiply::*;
use crate::add::add;
use crate::rounder::rounder;
use crate::packing;
use std::ops::Not;

/// Convert a float to a wider format (exact, no rounding).
fn convert_to_wider<B: Backend>(
    src: &FPFormat, dst: &FPFormat, uf: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let exp_ext = UnpackedFloat::<B>::exponent_width(dst) - UnpackedFloat::<B>::exponent_width(src);
    let sig_ext = UnpackedFloat::<B>::significand_width(dst) - UnpackedFloat::<B>::significand_width(src);
    uf.extend(exp_ext, sig_ext)
}

pub fn fma<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left_mul: &UnpackedFloat<B>, right_mul: &UnpackedFloat<B>,
    add_arg: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    // Multiply (exact, extended precision)
    let arith_mul = crate::multiply::arithmetic_multiply::<B>(fmt, left_mul, right_mul);
    let ext_fmt = FPFormat::new(fmt.exponent_width() + 1, fmt.significand_width() * 2);

    // Extend addend to match
    let ext_add = convert_to_wider::<B>(fmt, &ext_fmt, add_arg);

    // Apply multiply special cases to get proper flags (zero, inf, nan)
    let arith_sign = left_mul.get_sign().xor(right_mul.get_sign());
    let mul_with_flags = crate::multiply::add_multiply_special_cases::<B>(
        &ext_fmt, left_mul, right_mul, &arith_sign, &arith_mul);

    // Add in extended precision
    let add_result = crate::add::add::<B>(&ext_fmt, rm, &mul_with_flags, &ext_add, &B::Prop::new(true));

    // Round to target
    let rounded = rounder::<B>(fmt, rm, &add_result);

    // Special cases: need multiply special cases applied to the rounded result
    let rounded_mul = rounder::<B>(fmt, rm, &arith_mul);
    let mul_sign = left_mul.get_sign().xor(right_mul.get_sign());

    // Multiply special cases on the arithmetic result (for flags)
    let mul_nan = left_mul.get_nan().or(right_mul.get_nan());
    let mul_inf_zero = (left_mul.get_inf().and(right_mul.get_zero()))
        .or(&left_mul.get_zero().and(right_mul.get_inf()));
    let mul_is_nan = mul_nan.or(&mul_inf_zero);
    let mul_is_inf = left_mul.get_inf().or(right_mul.get_inf());
    let mul_is_zero = left_mul.get_zero().or(right_mul.get_zero());

    // Build the multiply-with-special-cases result
    let mul_with_special = ite_unpacked::<B>(
        &mul_is_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &mul_is_inf, &UnpackedFloat::make_inf(fmt, mul_sign.clone()),
            &ite_unpacked::<B>(
                &mul_is_zero, &UnpackedFloat::make_zero(fmt, mul_sign.clone()),
                &rounded_mul,
            ),
        ),
    );

    // If multiply result is zero (either input is zero), return add(0, addend)
    // which is just addend (with correct sign handling)
    let mul_result_zero = mul_is_zero.and(&mul_is_nan.clone().not());

    // Addition special cases
    let add_nan = mul_with_special.get_nan().or(add_arg.get_nan());
    let both_inf = mul_with_special.get_inf().and(add_arg.get_inf());
    let signs_compat = mul_with_special.get_sign().eq(add_arg.get_sign());
    let gen_nan = add_nan.or(&both_inf.and(&signs_compat.clone().not()));

    let gen_inf = (mul_with_special.get_inf().or(add_arg.get_inf()))
        .and(&gen_nan.clone().not());
    let sign_of_inf = B::ite_prop(mul_with_special.get_inf(),
        mul_with_special.get_sign(), add_arg.get_sign());

    let id_right = mul_with_special.get_zero().and(&add_arg.get_zero().clone().not());
    let id_left = mul_with_special.get_zero().clone().not().and(add_arg.get_zero());

    ite_unpacked::<B>(
        &gen_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &gen_inf, &UnpackedFloat::make_inf(fmt, sign_of_inf),
            &ite_unpacked::<B>(
                &id_right, add_arg,
                &ite_unpacked::<B>(
                    &id_left, &mul_with_special,
                    &rounded,
                ),
            ),
        ),
    )
}
