//! Fused multiply-add: fma(rm, a, b, c) = round(a * b + c)
//! Faithful transcription of C++ experimental branch.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::multiply::*;
use crate::add::{add, add_special_cases_with_id};
use crate::convert::convert_float_to_float;
use crate::rounder::rounder;
use std::ops::Not;

pub fn fma<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left_mul: &UnpackedFloat<B>, right_mul: &UnpackedFloat<B>,
    add_arg: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    // First: multiply (exact, extended precision)
    let arith_mul = arithmetic_multiply::<B>(fmt, left_mul, right_mul);

    // Determine extended format from the actual exponent width of the result
    let current_exp_width = arith_mul.get_exponent().width();
    let ext_fmt = FPFormat::new(current_exp_width, fmt.significand_width() * 2);

    // Extend exponent if needed to match the extended format
    let target_exp_width = UnpackedFloat::<B>::exponent_width(&ext_fmt);
    let extension = if target_exp_width >= current_exp_width {
        target_exp_width - current_exp_width
    } else { 0 };
    let formatted_mul = if extension > 0 {
        UnpackedFloat::new_full(
            arith_mul.nan.clone(), arith_mul.inf.clone(), arith_mul.zero.clone(),
            arith_mul.sign.clone(),
            arith_mul.exponent.extend(extension),
            arith_mul.significand.clone(),
        )
    } else {
        arith_mul.clone()
    };

    // Extend addend to match extended format
    let ext_add = convert_float_to_float::<B>(fmt, &ext_fmt, &RoundingMode::RTZ, add_arg);

    // Add in extended precision (arithmetic only, no special cases or rounding)
    let addition_result = crate::add::arithmetic_add::<B>(
        &ext_fmt, rm, &formatted_mul, &ext_add, &B::Prop::new(true));

    // Round to target format
    let rounded_result = rounder::<B>(fmt, rm, &addition_result);

    // Special cases:
    // 1. Need roundedMultiplyResult for the identity case (addArg is zero)
    let rounded_mul = rounder::<B>(fmt, rm, &formatted_mul);
    let full_mul_result = add_multiply_special_cases::<B>(
        fmt, left_mul, right_mul, rounded_mul.get_sign(), &rounded_mul);

    // 2. Need multiply flags on a dummy value (for the addition special cases)
    let dummy_zero = UnpackedFloat::<B>::make_zero(fmt, B::Prop::new(false));
    let dummy_value = UnpackedFloat::new(
        dummy_zero.get_sign().clone(),
        dummy_zero.get_exponent().clone(),
        dummy_zero.get_significand().clone(),
    );
    let mul_with_special = add_multiply_special_cases::<B>(
        fmt, left_mul, right_mul, &arith_mul.get_sign().clone(), &dummy_value);

    // 3. Compose: addition special cases with ID
    add_special_cases_with_id::<B>(
        fmt, rm, &mul_with_special, &full_mul_result, add_arg,
        &rounded_result, &B::Prop::new(true))
}
