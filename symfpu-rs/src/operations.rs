//! Compound bit-vector operations used by the core algorithms.

use crate::traits::*;
use std::ops::Not;

// --- Expanding operations ---

pub fn expanding_add<B: Backend>(op1: &B::SBV, op2: &B::SBV) -> B::SBV {
    op1.extend(1) + op2.extend(1)
}

pub fn expanding_subtract<B: Backend>(op1: &B::SBV, op2: &B::SBV) -> B::SBV {
    op1.extend(1) - op2.extend(1)
}

pub fn expanding_multiply<B: Backend>(op1: &B::UBV, op2: &B::UBV) -> B::UBV {
    let w = op1.width();
    op1.extend(w) * op2.extend(w)
}

pub fn expanding_add_with_carry_in<B: Backend>(
    op1: &B::SBV, op2: &B::SBV, cin: &B::Prop,
) -> B::SBV {
    let sum = op1.extend(1) + op2.extend(1);
    let w = sum.width();
    let carry = B::ite_sbv(cin, &B::SBV::one(w), &B::SBV::zero(w));
    sum.modular_add(&carry)
}

// --- Conditional operations ---

pub fn conditional_increment<B: Backend>(p: &B::Prop, b: &B::SBV) -> B::SBV {
    let w = b.width();
    let inc = B::ite_sbv(p, &B::SBV::one(w), &B::SBV::zero(w));
    b.clone() + inc
}

pub fn conditional_increment_ubv<B: Backend>(p: &B::Prop, b: &B::UBV) -> B::UBV {
    let w = b.width();
    let inc = B::ite_ubv(p, &B::UBV::one(w), &B::UBV::zero(w));
    b.clone() + inc
}

pub fn conditional_decrement<B: Backend>(p: &B::Prop, b: &B::SBV) -> B::SBV {
    let w = b.width();
    let dec = B::ite_sbv(p, &B::SBV::one(w), &B::SBV::zero(w));
    b.clone() - dec
}

pub fn conditional_left_shift_one<B: Backend>(p: &B::Prop, b: &B::UBV) -> B::UBV {
    let w = b.width();
    let shifted = b.modular_left_shift(&B::UBV::one(w));
    B::ite_ubv(p, &shifted, b)
}

pub fn conditional_right_shift_one<B: Backend>(p: &B::Prop, b: &B::UBV) -> B::UBV {
    let w = b.width();
    let shifted = b.clone() >> B::UBV::one(w);
    B::ite_ubv(p, &shifted, b)
}

pub fn conditional_negate<B: Backend>(p: &B::Prop, b: &B::UBV) -> B::UBV {
    B::ite_ubv(p, &(-b.clone()), b)
}

// --- Max/Min ---

pub fn max_sbv<B: Backend>(a: &B::SBV, b: &B::SBV) -> B::SBV {
    B::ite_sbv(&a.le(b), b, a)
}

pub fn min_sbv<B: Backend>(a: &B::SBV, b: &B::SBV) -> B::SBV {
    B::ite_sbv(&a.le(b), a, b)
}

pub fn collar<B: Backend>(op: &B::SBV, lower: &B::SBV, upper: &B::SBV) -> B::SBV {
    B::ite_sbv(
        &op.lt(lower), lower,
        &B::ite_sbv(&upper.lt(op), upper, op),
    )
}

// --- Normalise shift ---

pub struct NormaliseShiftResult<B: Backend> {
    pub normalised: B::UBV,
    pub shift_amount: B::UBV,
    pub is_zero: B::Prop,
}

pub fn normalise_shift<B: Backend>(input: &B::UBV) -> NormaliseShiftResult<B> {
    let width = input.width();
    let mut starting_mask = 1u64;
    while starting_mask * 2 < width { starting_mask *= 2; }

    let zero_case = input.is_all_zeros();
    let mut working = input.clone();
    let mut shift_amount: Option<B::UBV> = None;
    let mut deactivate = zero_case.clone();

    let mut i = starting_mask;
    while i > 0 {
        let new_deactivate = deactivate.or(
            &working.extract(width - 1, width - 1).is_all_ones()
        );
        deactivate = new_deactivate;

        let mask = B::UBV::all_ones(i).extend(width - i);
        let shift_val = B::UBV::from_val(width, i);
        let mask_shifted = mask << B::UBV::from_val(width, width - i);
        let shift_needed = deactivate.clone().not().and(&(mask_shifted & working.clone()).is_all_zeros());

        let shifted = B::ite_ubv(
            &shift_needed,
            &working.modular_left_shift(&B::UBV::from_val(width, i)),
            &working,
        );
        working = shifted;

        let bit = B::UBV::from_prop(&shift_needed);
        shift_amount = Some(match shift_amount {
            None => bit,
            Some(prev) => prev.append(&bit),
        });

        i >>= 1;
    }

    NormaliseShiftResult {
        normalised: working,
        shift_amount: shift_amount.unwrap(),
        is_zero: zero_case,
    }
}

// --- Order encode ---

pub fn order_encode<B: Backend>(op: &B::UBV) -> B::UBV {
    let w = op.width();
    let one_ext = B::UBV::one(w + 1);
    let op_ext = op.resize(w + 1);
    (one_ext.modular_left_shift(&op_ext)).modular_decrement().extract(w - 1, 0)
}

// --- Sticky right shift ---

pub fn right_shift_sticky_bit<B: Backend>(op: &B::UBV, shift: &B::UBV) -> B::UBV {
    let w = op.width();
    let mask = order_encode::<B>(shift);
    let sticky = B::ite_ubv(
        &(mask & op.clone()).is_all_zeros(),
        &B::UBV::zero(w),
        &B::UBV::one(w),
    );
    sticky
}

pub struct StickyRightShiftResult<B: Backend> {
    pub sign_extended_result: B::UBV,
    pub sticky_bit: B::UBV,
}

pub fn sticky_right_shift<B: Backend>(
    input: &B::UBV, shift_amount: &B::UBV,
) -> StickyRightShiftResult<B> {
    StickyRightShiftResult {
        sign_extended_result: input.sign_extend_right_shift(shift_amount),
        sticky_bit: right_shift_sticky_bit::<B>(input, shift_amount),
    }
}

// --- Fixed-point divide ---

pub struct ResultWithRemainderBit<B: Backend> {
    pub result: B::UBV,
    pub remainder_bit: B::Prop,
}

pub fn fixed_point_divide<B: Backend>(x: &B::UBV, y: &B::UBV) -> ResultWithRemainderBit<B> {
    let w = x.width();
    let ex = x.append(&B::UBV::zero(w - 1));
    let ey = y.extend(w - 1);
    let div = ex.div(&ey);
    let rem = ex.rem_bv(&ey);
    ResultWithRemainderBit {
        result: div.extract(w - 1, 0),
        remainder_bit: rem.is_all_zeros().not(),
    }
}

// --- Fixed-point sqrt ---

pub fn fixed_point_sqrt<B: Backend>(x: &B::UBV) -> ResultWithRemainderBit<B> {
    let input_width = x.width();
    let output_width = input_width - 1;
    let xcomp = x.append(&B::UBV::zero(input_width - 2));
    let mut working = B::UBV::one(output_width) << B::UBV::from_val(output_width, output_width - 1);

    for loc in (1..output_width).rev() {
        let shift = B::UBV::from_val(output_width, loc - 1);
        let candidate = working.clone() | (B::UBV::one(output_width) << shift.clone());
        let prod = expanding_multiply::<B>(&candidate, &candidate);
        let add_bit = prod.le(&xcomp);
        let bit_val = B::UBV::from_prop(&add_bit).extend(output_width - 1);
        working = working | (bit_val << shift);
    }

    let final_prod = expanding_multiply::<B>(&working, &working);
    ResultWithRemainderBit {
        remainder_bit: final_prod.eq_bv(&xcomp).not(),
        result: working,
    }
}

// --- Divide step (for remainder) ---

pub fn divide_step<B: Backend>(x: &B::UBV, y: &B::UBV) -> ResultWithRemainderBit<B> {
    let x_width = x.width();
    let can_subtract = x.ge(y);
    let sub = x.modular_add(&y.modular_negate());
    let step = B::ite_ubv(&can_subtract, &sub, x);
    ResultWithRemainderBit {
        result: step << B::UBV::one(x_width),
        remainder_bit: can_subtract,
    }
}
