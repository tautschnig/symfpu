//! Classification predicates.

use crate::traits::*;
use std::ops::Not;
use crate::unpacked_float::UnpackedFloat;

pub fn is_normal<B: Backend>(fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone().not()
        .and(&uf.get_inf().clone().not())
        .and(&uf.get_zero().clone().not())
        .and(&uf.in_normal_range(fmt, &B::Prop::new(true)))
}

pub fn is_subnormal<B: Backend>(fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone().not()
        .and(&uf.get_inf().clone().not())
        .and(&uf.get_zero().clone().not())
        .and(&uf.in_subnormal_range(fmt, &B::Prop::new(true)))
}

pub fn is_zero<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_zero().clone()
}

pub fn is_infinite<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_inf().clone()
}

pub fn is_nan<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone()
}

pub fn is_positive<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone().not().and(&uf.get_sign().clone().not())
}

pub fn is_negative<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone().not().and(uf.get_sign())
}

pub fn is_finite<B: Backend>(_fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::Prop {
    uf.get_nan().clone().not().and(&uf.get_inf().clone().not())
}
