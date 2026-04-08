//! Backend trait definition for SymFPU.
//!
//! SymFPU is generic over a "backend" that provides bit-vector types,
//! propositions, rounding modes, and floating-point format info.
//! By implementing this trait with concrete types (e.g., u64) you get
//! an executable soft-float library. By implementing it with symbolic
//! types (e.g., Z3 expressions) you get a bit-blasting encoder.

use std::fmt::Debug;
use std::ops::{
    Add, BitAnd, BitOr, Mul, Neg, Not, Shl, Shr, Sub,
};

/// Bit-width type (concrete, not symbolic).
pub type BitWidth = u64;

/// Floating-point format info (exponent width, significand width including hidden bit).
#[derive(Clone, Copy, Debug)]
pub struct FPFormat {
    exp_width: BitWidth,
    sig_width: BitWidth,
}

impl FPFormat {
    pub fn new(exp_width: BitWidth, sig_width: BitWidth) -> Self {
        assert!(exp_width > 1);
        assert!(sig_width > 1);
        Self { exp_width, sig_width }
    }
    pub fn exponent_width(&self) -> BitWidth { self.exp_width }
    pub fn significand_width(&self) -> BitWidth { self.sig_width }
    pub fn packed_width(&self) -> BitWidth { 1 + self.exp_width + (self.sig_width - 1) }
    pub fn packed_exponent_width(&self) -> BitWidth { self.exp_width }
    pub fn packed_significand_width(&self) -> BitWidth { self.sig_width - 1 }
}

/// Rounding mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundingMode {
    RNE, // Round to nearest, ties to even
    RNA, // Round to nearest, ties away
    RTP, // Round toward positive infinity
    RTN, // Round toward negative infinity
    RTZ, // Round toward zero
}

/// The backend trait. All SymFPU algorithms are generic over this.
///
/// # Contract (algebraic laws any implementation must satisfy)
///
/// ## Bit-vector operations:
/// - `(a + b).width() == a.width()` (width-preserving)
/// - `extend(a, k).width() == a.width() + k`
/// - `extract(a, u, l).width() == u - l + 1`
/// - `append(a, b).width() == a.width() + b.width()`
/// - `extract(append(a, b), a.width()+b.width()-1, b.width()) == a`
/// - `to_signed(to_unsigned(a)) == a` (value-preserving)
/// - `extend(contract(a, k), k) == a` when value fits
///
/// ## ITE operations:
/// - `ite(true, a, b) == a`
/// - `ite(false, a, b) == b`
/// - `ite(c, a, a) == a`
///
/// ## Proposition operations:
/// - `and(a, true) == a`, `or(a, false) == a`
/// - `not(not(a)) == a`
/// - `xor(a, b) == xor(b, a)`
pub trait Backend: Sized + Clone {
    /// Unsigned bit-vector type.
    type UBV: BitVector<Self> + Clone + Debug;
    /// Signed bit-vector type.
    type SBV: BitVector<Self> + Clone + Debug;
    /// Proposition (boolean) type.
    type Prop: Proposition<Self> + Clone + Debug;

    fn ite_ubv(c: &Self::Prop, t: &Self::UBV, f: &Self::UBV) -> Self::UBV;
    fn ite_sbv(c: &Self::Prop, t: &Self::SBV, f: &Self::SBV) -> Self::SBV;
    fn ite_prop(c: &Self::Prop, t: &Self::Prop, f: &Self::Prop) -> Self::Prop;
    fn ite_rm(c: &Self::Prop, t: &RoundingMode, f: &RoundingMode) -> RoundingMode;
}

/// Proposition (boolean) operations.
pub trait Proposition<B: Backend>: Clone +
    Not<Output = Self>
    + Sized
{
    fn new(b: bool) -> Self;
    fn and(&self, other: &Self) -> Self;
    fn or(&self, other: &Self) -> Self;
    fn eq(&self, other: &Self) -> Self;
    fn xor(&self, other: &Self) -> Self;
    fn implies(&self, other: &Self) -> Self {
        self.clone().not().or(other)
    }
}

/// Bit-vector operations (shared by signed and unsigned).
pub trait BitVector<B: Backend>:
    Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Neg<Output = Self>
    + BitAnd<Output = Self>
    + BitOr<Output = Self>
    + Shl<Output = Self>
    + Shr<Output = Self>
    + Not<Output = Self>
    + Sized
{
    fn width(&self) -> BitWidth;

    // Constants
    fn zero(w: BitWidth) -> Self;
    fn one(w: BitWidth) -> Self;
    fn all_ones(w: BitWidth) -> Self;
    fn from_val(w: BitWidth, v: u64) -> Self;

    // Predicates
    fn is_all_zeros(&self) -> B::Prop;
    fn is_all_ones(&self) -> B::Prop;

    // Comparisons
    fn eq_bv(&self, other: &Self) -> B::Prop;
    fn lt(&self, other: &Self) -> B::Prop;
    fn le(&self, other: &Self) -> B::Prop;
    fn gt(&self, other: &Self) -> B::Prop;
    fn ge(&self, other: &Self) -> B::Prop;

    // Bit manipulation
    fn extract(&self, upper: BitWidth, lower: BitWidth) -> Self;
    fn extend(&self, extra: BitWidth) -> Self;
    fn contract(&self, reduction: BitWidth) -> Self;
    fn resize(&self, new_width: BitWidth) -> Self;
    fn match_width(&self, target: &Self) -> Self {
        assert!(self.width() <= target.width());
        self.extend(target.width() - self.width())
    }
    fn append(&self, lower: &Self) -> Self;

    // Modular operations (no overflow check)
    fn modular_add(&self, other: &Self) -> Self;
    fn modular_negate(&self) -> Self;
    fn modular_increment(&self) -> Self;
    fn modular_decrement(&self) -> Self;
    fn modular_left_shift(&self, amount: &Self) -> Self;

    // Shifts
    fn sign_extend_right_shift(&self, amount: &Self) -> Self;

    // Increment/decrement (checked)
    fn increment(&self) -> Self;
    fn decrement(&self) -> Self;

    // Division
    fn div(&self, other: &Self) -> Self;
    fn rem_bv(&self, other: &Self) -> Self;

    // Conversion between signed/unsigned
    fn to_signed(&self) -> B::SBV;
    fn to_unsigned(&self) -> B::UBV;

    // From proposition
    fn from_prop(p: &B::Prop) -> Self;
}
