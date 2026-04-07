//! Concrete executable backend using u64/i64.
//! Equivalent to C++ simpleExecutable.

use crate::traits::*;
use std::ops::{Add, BitAnd, BitOr, Mul, Neg, Not, Shl, Shr, Sub};

// --- Proposition = bool ---

impl<B: Backend<Prop = bool>> Proposition<B> for bool {
    fn new(b: bool) -> Self { b }
    fn and(&self, other: &Self) -> Self { *self && *other }
    fn or(&self, other: &Self) -> Self { *self || *other }
    fn eq(&self, other: &Self) -> Self { *self == *other }
    fn xor(&self, other: &Self) -> Self { *self ^ *other }
}

// --- Bit-vector backed by u64 (unsigned) or i64 (signed) ---

#[derive(Clone, Copy, Debug)]
pub struct UBV { width: BitWidth, value: u64 }

#[derive(Clone, Copy, Debug)]
pub struct SBV { width: BitWidth, value: i64 }

fn mask(w: BitWidth) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

fn make_representable_u(w: BitWidth, v: u64) -> u64 { v & mask(w) }

fn make_representable_s(w: BitWidth, v: i64) -> i64 {
    if w >= 64 { return v; }
    let m = mask(w);
    let raw = (v as u64) & m;
    // Sign-extend from bit w-1
    if w > 0 && (raw >> (w - 1)) & 1 == 1 {
        (raw | !m) as i64
    } else {
        raw as i64
    }
}

impl UBV {
    pub fn new(w: BitWidth, v: u64) -> Self {
        Self { width: w, value: make_representable_u(w, v) }
    }
    pub fn contents(&self) -> u64 { self.value }
}

impl SBV {
    pub fn new(w: BitWidth, v: i64) -> Self {
        Self { width: w, value: make_representable_s(w, v) }
    }
    pub fn contents(&self) -> i64 { self.value }
}

// --- Operator impls for UBV ---

impl Add for UBV {
    type Output = Self;
    fn add(self, rhs: Self) -> Self { UBV::new(self.width, self.value.wrapping_add(rhs.value)) }
}
impl Sub for UBV {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self { UBV::new(self.width, self.value.wrapping_sub(rhs.value)) }
}
impl Mul for UBV {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self { UBV::new(self.width, self.value.wrapping_mul(rhs.value)) }
}
impl Neg for UBV {
    type Output = Self;
    fn neg(self) -> Self { UBV::new(self.width, (self.value as i64).wrapping_neg() as u64) }
}
impl BitAnd for UBV {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self { UBV::new(self.width, self.value & rhs.value) }
}
impl BitOr for UBV {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self { UBV::new(self.width, self.value | rhs.value) }
}
impl Not for UBV {
    type Output = Self;
    fn not(self) -> Self { UBV::new(self.width, !self.value) }
}
impl Shl for UBV {
    type Output = Self;
    fn shl(self, rhs: Self) -> Self {
        if rhs.value >= self.width { UBV::new(self.width, 0) }
        else { UBV::new(self.width, self.value << rhs.value) }
    }
}
impl Shr for UBV {
    type Output = Self;
    fn shr(self, rhs: Self) -> Self {
        if rhs.value >= self.width { UBV::new(self.width, 0) }
        else { UBV::new(self.width, self.value >> rhs.value) }
    }
}

// --- Operator impls for SBV ---

impl Add for SBV {
    type Output = Self;
    fn add(self, rhs: Self) -> Self { SBV::new(self.width, self.value.wrapping_add(rhs.value)) }
}
impl Sub for SBV {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self { SBV::new(self.width, self.value.wrapping_sub(rhs.value)) }
}
impl Mul for SBV {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self { SBV::new(self.width, self.value.wrapping_mul(rhs.value)) }
}
impl Neg for SBV {
    type Output = Self;
    fn neg(self) -> Self { SBV::new(self.width, self.value.wrapping_neg()) }
}
impl BitAnd for SBV {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self { SBV::new(self.width, self.value & rhs.value) }
}
impl BitOr for SBV {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self { SBV::new(self.width, self.value | rhs.value) }
}
impl Not for SBV {
    type Output = Self;
    fn not(self) -> Self { SBV::new(self.width, !self.value) }
}
impl Shl for SBV {
    type Output = Self;
    fn shl(self, rhs: Self) -> Self {
        if rhs.value as u64 >= self.width { SBV::new(self.width, 0) }
        else { SBV::new(self.width, self.value << rhs.value) }
    }
}
impl Shr for SBV {
    type Output = Self;
    fn shr(self, rhs: Self) -> Self {
        if rhs.value as u64 >= self.width { SBV::new(self.width, if self.value < 0 { -1 } else { 0 }) }
        else { SBV::new(self.width, self.value >> rhs.value) } // arithmetic shift
    }
}

// --- BitVector trait for UBV ---

impl BitVector<Exec> for UBV {
    fn width(&self) -> BitWidth { self.width }
    fn zero(w: BitWidth) -> Self { UBV::new(w, 0) }
    fn one(w: BitWidth) -> Self { UBV::new(w, 1) }
    fn all_ones(w: BitWidth) -> Self { UBV::new(w, mask(w)) }
    fn from_val(w: BitWidth, v: u64) -> Self { UBV::new(w, v) }

    fn is_all_zeros(&self) -> bool { self.value == 0 }
    fn is_all_ones(&self) -> bool { (self.value & mask(self.width)) == mask(self.width) }

    fn eq_bv(&self, other: &Self) -> bool { self.value == other.value }
    fn lt(&self, other: &Self) -> bool { self.value < other.value }
    fn le(&self, other: &Self) -> bool { self.value <= other.value }
    fn gt(&self, other: &Self) -> bool { self.value > other.value }
    fn ge(&self, other: &Self) -> bool { self.value >= other.value }

    fn extract(&self, upper: BitWidth, lower: BitWidth) -> Self {
        let new_w = upper - lower + 1;
        UBV::new(new_w, (self.value >> lower) & mask(new_w))
    }
    fn extend(&self, extra: BitWidth) -> Self {
        UBV::new(self.width + extra, self.value) // zero-extend
    }
    fn contract(&self, reduction: BitWidth) -> Self {
        UBV::new(self.width - reduction, self.value)
    }
    fn resize(&self, new_w: BitWidth) -> Self {
        UBV::new(new_w, make_representable_u(new_w, self.value))
    }
    fn append(&self, lower: &Self) -> Self {
        let new_w = self.width + lower.width;
        UBV::new(new_w, (self.value << lower.width) | lower.value)
    }

    fn modular_add(&self, other: &Self) -> Self { UBV::new(self.width, self.value.wrapping_add(other.value)) }
    fn modular_negate(&self) -> Self { UBV::new(self.width, (self.value as i64).wrapping_neg() as u64) }
    fn modular_increment(&self) -> Self { UBV::new(self.width, self.value.wrapping_add(1)) }
    fn modular_decrement(&self) -> Self { UBV::new(self.width, self.value.wrapping_sub(1)) }
    fn modular_left_shift(&self, amount: &Self) -> Self {
        if amount.value >= self.width { UBV::new(self.width, 0) }
        else { UBV::new(self.width, self.value << amount.value) }
    }

    fn sign_extend_right_shift(&self, amount: &Self) -> Self {
        // Treat as signed, arithmetic right shift
        let sv = make_representable_s(self.width, self.value as i64);
        if amount.value >= self.width {
            UBV::new(self.width, if sv < 0 { mask(self.width) } else { 0 })
        } else {
            UBV::new(self.width, (sv >> amount.value) as u64)
        }
    }

    fn increment(&self) -> Self { UBV::new(self.width, self.value + 1) }
    fn decrement(&self) -> Self { UBV::new(self.width, self.value - 1) }

    fn div(&self, other: &Self) -> Self { UBV::new(self.width, self.value / other.value) }
    fn rem_bv(&self, other: &Self) -> Self { UBV::new(self.width, self.value % other.value) }

    fn to_signed(&self) -> SBV { SBV::new(self.width, make_representable_s(self.width, self.value as i64)) }
    fn to_unsigned(&self) -> UBV { *self }

    fn from_prop(p: &bool) -> Self { UBV::new(1, if *p { 1 } else { 0 }) }
}

// --- BitVector trait for SBV ---

impl BitVector<Exec> for SBV {
    fn width(&self) -> BitWidth { self.width }
    fn zero(w: BitWidth) -> Self { SBV::new(w, 0) }
    fn one(w: BitWidth) -> Self { SBV::new(w, 1) }
    fn all_ones(w: BitWidth) -> Self { SBV::new(w, -1) }
    fn from_val(w: BitWidth, v: u64) -> Self { SBV::new(w, v as i64) }

    fn is_all_zeros(&self) -> bool { self.value == 0 }
    fn is_all_ones(&self) -> bool { make_representable_s(self.width, self.value) == make_representable_s(self.width, -1) }

    fn eq_bv(&self, other: &Self) -> bool { self.value == other.value }
    fn lt(&self, other: &Self) -> bool { self.value < other.value }
    fn le(&self, other: &Self) -> bool { self.value <= other.value }
    fn gt(&self, other: &Self) -> bool { self.value > other.value }
    fn ge(&self, other: &Self) -> bool { self.value >= other.value }

    fn extract(&self, upper: BitWidth, lower: BitWidth) -> Self {
        let new_w = upper - lower + 1;
        SBV::new(new_w, ((self.value as u64 >> lower) & mask(new_w)) as i64)
    }
    fn extend(&self, extra: BitWidth) -> Self {
        SBV::new(self.width + extra, self.value) // sign-extend (value preserved)
    }
    fn contract(&self, reduction: BitWidth) -> Self {
        SBV::new(self.width - reduction, self.value)
    }
    fn resize(&self, new_w: BitWidth) -> Self {
        SBV::new(new_w, make_representable_s(new_w, self.value))
    }
    fn append(&self, lower: &Self) -> Self {
        let new_w = self.width + lower.width;
        SBV::new(new_w, (((self.value as u64) << lower.width) | (lower.value as u64 & mask(lower.width))) as i64)
    }

    fn modular_add(&self, other: &Self) -> Self { SBV::new(self.width, self.value.wrapping_add(other.value)) }
    fn modular_negate(&self) -> Self { SBV::new(self.width, self.value.wrapping_neg()) }
    fn modular_increment(&self) -> Self { SBV::new(self.width, self.value.wrapping_add(1)) }
    fn modular_decrement(&self) -> Self { SBV::new(self.width, self.value.wrapping_sub(1)) }
    fn modular_left_shift(&self, amount: &Self) -> Self {
        if amount.value as u64 >= self.width { SBV::new(self.width, 0) }
        else { SBV::new(self.width, ((self.value as u64) << amount.value) as i64) }
    }

    fn sign_extend_right_shift(&self, amount: &Self) -> Self {
        if amount.value as u64 >= self.width {
            SBV::new(self.width, if self.value < 0 { -1 } else { 0 })
        } else {
            SBV::new(self.width, self.value >> amount.value)
        }
    }

    fn increment(&self) -> Self { SBV::new(self.width, self.value + 1) }
    fn decrement(&self) -> Self { SBV::new(self.width, self.value - 1) }

    fn div(&self, other: &Self) -> Self { SBV::new(self.width, self.value / other.value) }
    fn rem_bv(&self, other: &Self) -> Self { SBV::new(self.width, self.value % other.value) }

    fn to_signed(&self) -> SBV { *self }
    fn to_unsigned(&self) -> UBV { UBV::new(self.width, self.value as u64) }

    fn from_prop(p: &bool) -> Self { SBV::new(1, if *p { 1 } else { 0 }) }
}

// --- The Exec backend ---

#[derive(Clone, Debug)]
pub struct Exec;

impl Backend for Exec {
    type UBV = UBV;
    type SBV = SBV;
    type Prop = bool;

    fn ite_ubv(c: &bool, t: &UBV, f: &UBV) -> UBV { if *c { *t } else { *f } }
    fn ite_sbv(c: &bool, t: &SBV, f: &SBV) -> SBV { if *c { *t } else { *f } }
    fn ite_prop(c: &bool, t: &bool, f: &bool) -> bool { if *c { *t } else { *f } }
    fn ite_rm(c: &bool, t: &RoundingMode, f: &RoundingMode) -> RoundingMode { if *c { *t } else { *f } }
}
