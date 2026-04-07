//! Sign manipulation operations.

use crate::traits::*;
use std::ops::Not;
use crate::unpacked_float::UnpackedFloat;

pub fn negate<B: Backend>(fmt: &FPFormat, uf: &UnpackedFloat<B>) -> UnpackedFloat<B> {
    uf.with_sign(uf.get_sign().clone().not())
}

pub fn absolute<B: Backend>(fmt: &FPFormat, uf: &UnpackedFloat<B>) -> UnpackedFloat<B> {
    uf.with_sign(B::Prop::new(false))
}
