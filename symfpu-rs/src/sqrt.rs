//! Square root of arbitrary precision floats.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use crate::rounder::{rounder, rounding_decision};
use std::ops::Not;

fn add_sqrt_special_cases<B: Backend>(
    fmt: &FPFormat, uf: &UnpackedFloat<B>, sign: &B::Prop,
    result: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let gen_nan = uf.get_sign().and(&uf.get_zero().clone().not());
    let is_nan = uf.get_nan().or(&gen_nan);
    let is_inf = uf.get_inf().and(&uf.get_sign().clone().not());
    let is_zero = uf.get_zero().clone();

    ite_unpacked::<B>(
        &is_nan, &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &is_inf, &UnpackedFloat::make_inf(fmt, B::Prop::new(false)),
            &ite_unpacked::<B>(
                &is_zero, &UnpackedFloat::make_zero(fmt, sign.clone()),
                result,
            ),
        ),
    )
}

fn arithmetic_sqrt<B: Backend>(
    fmt: &FPFormat, uf: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let sqrt_sign = uf.get_sign().clone();
    let exp = uf.get_exponent();
    let exp_width = exp.width();
    let exp_even = (exp.clone() & B::SBV::one(exp_width)).is_all_zeros();
    let exp_halved = exp.sign_extend_right_shift(&B::SBV::one(exp_width));

    let aligned_sig = conditional_left_shift_one::<B>(
        &exp_even.clone().not(),
        &uf.get_significand().extend(1).append(&B::UBV::zero(1)),
    );

    let sqrtd = fixed_point_sqrt::<B>(&aligned_sig);
    let finished_sig = sqrtd.result.append(&B::UBV::from_prop(&sqrtd.remainder_bit));

    UnpackedFloat::new(sqrt_sign, exp_halved, finished_sig)
}

pub fn sqrt<B: Backend>(
    fmt: &FPFormat, rm: &RoundingMode, uf: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    let sqrt_result = arithmetic_sqrt::<B>(fmt, uf);
    let rounded = rounder::<B>(fmt, rm, &sqrt_result);
    add_sqrt_special_cases::<B>(fmt, uf, rounded.get_sign(), &rounded)
}
