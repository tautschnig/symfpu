//! Multiplication of arbitrary precision floats.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::rounder::rounder;
use std::ops::Not;

pub fn add_multiply_special_cases<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    sign: &B::Prop, result: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let either_nan = left.get_nan().or(right.get_nan());
    let gen_nan = (left.get_inf().and(right.get_zero()))
        .or(&left.get_zero().and(right.get_inf()));
    let is_nan = either_nan.or(&gen_nan);
    let is_inf = left.get_inf().or(right.get_inf());
    let is_zero = left.get_zero().or(right.get_zero());

    ite_unpacked::<B>(
        &is_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &is_inf, &UnpackedFloat::make_inf(fmt, sign.clone()),
            &ite_unpacked::<B>(
                &is_zero, &UnpackedFloat::make_zero(fmt, sign.clone()),
                result,
            ),
        ),
    )
}

pub fn arithmetic_multiply<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let mul_sign = left.get_sign().xor(right.get_sign());
    let sig_product = expanding_multiply::<B>(left.get_significand(), right.get_significand());
    let sp_width = sig_product.width();
    let top_bit = sig_product.extract(sp_width - 1, sp_width - 1);
    let top_bit_set = top_bit.is_all_ones();
    let aligned_sig = conditional_left_shift_one::<B>(&top_bit_set.clone().not(), &sig_product);
    let aligned_exp = expanding_add_with_carry_in::<B>(
        left.get_exponent(), right.get_exponent(), &top_bit_set);
    UnpackedFloat::new(mul_sign, aligned_exp, aligned_sig)
}

pub fn multiply<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let mul_result = arithmetic_multiply::<B>(fmt, left, right);
    let rounded = rounder::<B>(fmt, rm, &mul_result);
    add_multiply_special_cases::<B>(fmt, left, right, rounded.get_sign(), &rounded)
}
