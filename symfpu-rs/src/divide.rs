//! Division of arbitrary precision floats.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::rounder::rounder;
use std::ops::Not;

fn add_divide_special_cases<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    sign: &B::Prop, result: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let either_nan = left.get_nan().or(right.get_nan());
    let gen_nan = (left.get_inf().and(right.get_inf()))
        .or(&left.get_zero().and(right.get_zero()));
    let is_nan = either_nan.or(&gen_nan);
    let is_inf = (left.get_zero().clone().not().and(right.get_zero()))
        .or(&left.get_inf().and(&right.get_inf().clone().not()));
    let is_zero = (left.get_inf().clone().not().and(right.get_inf()))
        .or(&left.get_zero().and(&right.get_zero().clone().not()));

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

fn arithmetic_divide<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let div_sign = left.get_sign().xor(right.get_sign());
    let exp_diff = expanding_subtract::<B>(left.get_exponent(), right.get_exponent());

    let ext_num = left.get_significand().append(&B::UBV::zero(2));
    let ext_den = right.get_significand().append(&B::UBV::zero(2));
    let divided = fixed_point_divide::<B>(&ext_num, &ext_den);

    let res_width = divided.result.width();
    let top_bit = divided.result.extract(res_width - 1, res_width - 1);
    let top_bit_set = top_bit.is_all_ones();

    let aligned_exp = conditional_decrement::<B>(&top_bit_set.clone().not(), &exp_diff);
    let aligned_sig = conditional_left_shift_one::<B>(&top_bit_set.clone().not(), &divided.result);
    let finished_sig = aligned_sig.clone()
        | B::UBV::from_prop(&divided.remainder_bit).extend(res_width - 1);

    UnpackedFloat::new(div_sign, aligned_exp.extend(1), finished_sig)
}

pub fn divide<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode,
    left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let div_result = arithmetic_divide::<B>(fmt, left, right);
    let rounded = rounder::<B>(fmt, rm, &div_result);
    add_divide_special_cases::<B>(fmt, left, right, rounded.get_sign(), &rounded)
}
