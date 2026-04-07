//! The unpacked floating-point representation.
//!
//! An unpacked float has explicit NaN/Inf/Zero flags, an unbiased signed
//! exponent, and a significand with explicit leading bit. Subnormals are
//! normalized (shifted left with adjusted exponent).

use crate::traits::*;
use std::ops::Not;
use crate::operations::*;

/// Unpacked floating-point number, generic over backend B.
#[derive(Clone, Debug)]
pub struct UnpackedFloat<B: Backend> {
    pub nan: B::Prop,
    pub inf: B::Prop,
    pub zero: B::Prop,
    pub sign: B::Prop,
    pub exponent: B::SBV,
    pub significand: B::UBV,
}

impl<B: Backend> UnpackedFloat<B> {
    /// Construct from components (normal number — flags are false).
    pub fn new(sign: B::Prop, exponent: B::SBV, significand: B::UBV) -> Self {
        Self {
            nan: B::Prop::new(false),
            inf: B::Prop::new(false),
            zero: B::Prop::new(false),
            sign,
            exponent,
            significand,
        }
    }

    /// Construct with all fields.
    pub fn new_full(
        nan: B::Prop, inf: B::Prop, zero: B::Prop,
        sign: B::Prop, exponent: B::SBV, significand: B::UBV,
    ) -> Self {
        Self { nan, inf, zero, sign, exponent, significand }
    }

    /// Copy with overridden sign.
    pub fn with_sign(&self, sign: B::Prop) -> Self {
        Self {
            nan: self.nan.clone(),
            inf: self.inf.clone(),
            zero: self.zero.clone(),
            sign: B::ite_prop(&self.nan, &self.sign, &sign),
            exponent: self.exponent.clone(),
            significand: self.significand.clone(),
        }
    }

    // --- Format calculations ---

    pub fn exponent_width(fmt: &FPFormat) -> BitWidth {
        let mut width = fmt.exponent_width();
        let min_exp = ((1u64 << (width - 1)) - 2) + (fmt.significand_width() - 1);
        while (1u64 << (width - 1)) < min_exp {
            width += 1;
        }
        width
    }

    pub fn significand_width(fmt: &FPFormat) -> BitWidth {
        fmt.significand_width()
    }

    pub fn bias(fmt: &FPFormat) -> B::SBV {
        let w = Self::exponent_width(fmt);
        let one = B::SBV::one(w);
        let shift = B::SBV::from_val(w, fmt.exponent_width() - 1);
        (one << shift) - B::SBV::one(w)
    }

    pub fn max_normal_exponent(fmt: &FPFormat) -> B::SBV {
        Self::bias(fmt)
    }

    pub fn min_normal_exponent(fmt: &FPFormat) -> B::SBV {
        let w = Self::exponent_width(fmt);
        -(Self::bias(fmt) - B::SBV::one(w))
    }

    pub fn max_subnormal_exponent(fmt: &FPFormat) -> B::SBV {
        -Self::bias(fmt)
    }

    pub fn min_subnormal_exponent(fmt: &FPFormat) -> B::SBV {
        let w = Self::exponent_width(fmt);
        let sw = Self::significand_width(fmt);
        Self::max_subnormal_exponent(fmt) - B::SBV::from_val(w, sw - 2)
    }

    pub fn leading_one(sig_width: BitWidth) -> B::UBV {
        let one = B::UBV::one(sig_width);
        let shift = B::UBV::from_val(sig_width, sig_width - 1);
        one << shift
    }

    // --- Default values for special floats ---

    fn default_exponent(fmt: &FPFormat) -> B::SBV {
        B::SBV::zero(Self::exponent_width(fmt))
    }

    fn default_significand(fmt: &FPFormat) -> B::UBV {
        Self::leading_one(Self::significand_width(fmt))
    }

    // --- Special value constructors ---

    pub fn make_zero(fmt: &FPFormat, sign: B::Prop) -> Self {
        Self::new_full(
            B::Prop::new(false), B::Prop::new(false), B::Prop::new(true),
            sign, Self::default_exponent(fmt), Self::default_significand(fmt),
        )
    }

    pub fn make_inf(fmt: &FPFormat, sign: B::Prop) -> Self {
        Self::new_full(
            B::Prop::new(false), B::Prop::new(true), B::Prop::new(false),
            sign, Self::default_exponent(fmt), Self::default_significand(fmt),
        )
    }

    pub fn make_nan(fmt: &FPFormat) -> Self {
        Self::new_full(
            B::Prop::new(true), B::Prop::new(false), B::Prop::new(false),
            B::Prop::new(false), Self::default_exponent(fmt), Self::default_significand(fmt),
        )
    }

    // --- Accessors ---

    pub fn get_nan(&self) -> &B::Prop { &self.nan }
    pub fn get_inf(&self) -> &B::Prop { &self.inf }
    pub fn get_zero(&self) -> &B::Prop { &self.zero }
    pub fn get_sign(&self) -> &B::Prop { &self.sign }
    pub fn get_exponent(&self) -> &B::SBV { &self.exponent }
    pub fn get_significand(&self) -> &B::UBV { &self.significand }

    pub fn is_positive_inf(&self) -> B::Prop {
        self.inf.and(&self.sign.clone().not())
    }

    pub fn is_negative_inf(&self) -> B::Prop {
        self.inf.and(&self.sign)
    }

    // --- Extend ---

    pub fn extend(&self, exp_ext: BitWidth, sig_ext: BitWidth) -> Self {
        let new_sig = if sig_ext > 0 {
            let extended = self.significand.extend(sig_ext);
            let shift = B::UBV::from_val(extended.width(), sig_ext);
            extended << shift
        } else {
            self.significand.clone()
        };
        Self::new_full(
            self.nan.clone(), self.inf.clone(), self.zero.clone(),
            self.sign.clone(),
            if exp_ext > 0 { self.exponent.extend(exp_ext) } else { self.exponent.clone() },
            new_sig,
        )
    }

    // --- Normalise up ---

    pub fn normalise_up(&self) -> Self {
        let normal = normalise_shift::<B>(&self.significand);
        let exp_width = self.exponent.width();
        let shift_amount = normal.shift_amount.resize(exp_width).to_signed();
        let corrected_exp = self.exponent.clone() - shift_amount;
        Self::new(self.sign.clone(), corrected_exp, normal.normalised)
    }

    pub fn normalise_up_detect_zero(&self, fmt: &FPFormat) -> Self {
        let normal = normalise_shift::<B>(&self.significand);
        let exp_width = self.exponent.width();
        let shift_amount = normal.shift_amount.resize(exp_width).to_signed();
        let corrected_exp = self.exponent.clone() - shift_amount;
        let normalised = Self::new(self.sign.clone(), corrected_exp, normal.normalised);
        ite_unpacked::<B>(&normal.is_zero, &Self::make_zero(fmt, self.sign.clone()), &normalised)
    }

    // --- Subnormal amount ---

    pub fn get_subnormal_amount(&self, fmt: &FPFormat) -> B::SBV {
        max_sbv::<B>(
            &(Self::min_normal_exponent(fmt) - self.exponent.clone()),
            &B::SBV::zero(self.exponent.width()),
        )
    }

    // --- Range checks ---

    pub fn in_normal_range(&self, fmt: &FPFormat, known_in_format: &B::Prop) -> B::Prop {
        let min = Self::min_normal_exponent(fmt);
        let max = Self::max_normal_exponent(fmt);
        min.le(&self.exponent).and(
            &self.exponent.le(&max).or(known_in_format)
        )
    }

    pub fn in_subnormal_range(&self, fmt: &FPFormat, known_in_format: &B::Prop) -> B::Prop {
        let upper = self.in_normal_range(fmt, &B::Prop::new(false)).not();
        let min = Self::min_subnormal_exponent(fmt);
        (min.le(&self.exponent).or(known_in_format)).and(&upper)
    }
}

/// ITE on unpacked floats.
pub fn ite_unpacked<B: Backend>(
    c: &B::Prop, t: &UnpackedFloat<B>, f: &UnpackedFloat<B>,
) -> UnpackedFloat<B> {
    UnpackedFloat::new_full(
        B::ite_prop(c, &t.nan, &f.nan),
        B::ite_prop(c, &t.inf, &f.inf),
        B::ite_prop(c, &t.zero, &f.zero),
        B::ite_prop(c, &t.sign, &f.sign),
        B::ite_sbv(c, &t.exponent, &f.exponent),
        B::ite_ubv(c, &t.significand, &f.significand),
    )
}
