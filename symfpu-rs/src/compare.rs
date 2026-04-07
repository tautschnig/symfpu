//! Comparison between floating-point numbers.

use crate::traits::*;
use crate::unpacked_float::*;
use std::ops::Not;

/// IEEE 754 equality: +0 == -0, NaN != NaN.
pub fn ieee754_equal<B: Backend>(
    _fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> B::Prop {
    let neither_nan = left.get_nan().clone().not().and(&right.get_nan().clone().not());
    let both_zero = left.get_zero().and(right.get_zero());
    let neither_zero = left.get_zero().clone().not().and(&right.get_zero().clone().not());

    let flags_and_exp = neither_nan.and(
        &both_zero.or(&neither_zero.and(
            &left.get_inf().eq(right.get_inf()).and(
                &left.get_sign().eq(right.get_sign()).and(
                    &left.get_exponent().eq_bv(right.get_exponent())
                )
            )
        ))
    );

    B::ite_prop(&flags_and_exp,
        &left.get_significand().eq_bv(right.get_significand()),
        &B::Prop::new(false))
}

/// Ordering: less-than with IEEE 754 NaN semantics.
fn ordering<B: Backend>(
    _fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    equality: &B::Prop,
) -> B::Prop {
    let neither_nan = left.get_nan().clone().not().and(&right.get_nan().clone().not());

    let inf_case = (left.is_negative_inf().and(
        &B::ite_prop(equality, &B::Prop::new(true), &right.is_negative_inf().not())))
        .or(&right.is_positive_inf().and(
            &B::ite_prop(equality, &B::Prop::new(true), &left.is_positive_inf().not())))
        .or(&B::ite_prop(equality,
            &left.get_inf().and(&right.get_inf().and(&left.get_sign().eq(right.get_sign()))),
            &B::Prop::new(false)));

    let zero_case = (left.get_zero().and(&right.get_zero().clone().not().and(&right.get_sign().clone().not())))
        .or(&right.get_zero().and(&left.get_zero().clone().not().and(left.get_sign())))
        .or(&B::ite_prop(equality, &left.get_zero().and(right.get_zero()), &B::Prop::new(false)));

    let normal_or_sub = left.get_nan().clone().not()
        .and(&right.get_nan().clone().not())
        .and(&left.get_inf().clone().not())
        .and(&right.get_inf().clone().not())
        .and(&left.get_zero().clone().not())
        .and(&right.get_zero().clone().not());

    let neg_lt_pos = normal_or_sub.and(&left.get_sign().and(&right.get_sign().clone().not()));
    let exp_needed = normal_or_sub.and(&left.get_sign().eq(right.get_sign()));

    let pos_case = left.get_sign().clone().not().and(&right.get_sign().clone().not())
        .and(&left.get_exponent().lt(right.get_exponent()));
    let neg_case = left.get_sign().and(right.get_sign())
        .and(&left.get_exponent().gt(right.get_exponent()));

    let exp_equal = left.get_exponent().eq_bv(right.get_exponent());
    let sig_needed = exp_needed.and(&exp_equal);

    let pos_eq_case = left.get_sign().clone().not().and(&right.get_sign().clone().not())
        .and(&left.get_significand().lt(right.get_significand()));
    let neg_eq_case = left.get_sign().and(right.get_sign())
        .and(&left.get_significand().gt(right.get_significand()));
    let pos_eq_case_eq = left.get_sign().clone().not().and(&right.get_sign().clone().not())
        .and(&left.get_significand().le(right.get_significand()));
    let neg_eq_case_eq = left.get_sign().and(right.get_sign())
        .and(&left.get_significand().ge(right.get_significand()));

    B::ite_prop(
        &normal_or_sub.clone().not(),
        &neither_nan.and(&inf_case.or(&zero_case)),
        &B::ite_prop(
            &exp_needed.clone().not(),
            &neg_lt_pos,
            &B::ite_prop(
                &sig_needed.clone().not(),
                &pos_case.or(&neg_case),
                &B::ite_prop(equality,
                    &pos_eq_case_eq.or(&neg_eq_case_eq),
                    &pos_eq_case.or(&neg_eq_case)),
            ),
        ),
    )
}

pub fn less_than<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> B::Prop {
    ordering::<B>(fmt, left, right, &B::Prop::new(false))
}

pub fn less_than_or_equal<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
) -> B::Prop {
    ordering::<B>(fmt, left, right, &B::Prop::new(true))
}

pub fn max<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    zero_case: &B::Prop,
) -> UnpackedFloat<B> {
    ite_unpacked::<B>(
        &left.get_nan().or(&ordering::<B>(fmt, left, right, zero_case)),
        right, left,
    )
}

pub fn min<B: Backend>(
    fmt: &FPFormat, left: &UnpackedFloat<B>, right: &UnpackedFloat<B>,
    zero_case: &B::Prop,
) -> UnpackedFloat<B> {
    ite_unpacked::<B>(
        &right.get_nan().or(&ordering::<B>(fmt, left, right, zero_case)),
        left, right,
    )
}
