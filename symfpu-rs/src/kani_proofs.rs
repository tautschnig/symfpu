//! Kani proof harnesses for SymFPU-RS.
//!
//! Each harness verifies a specific operation for ALL inputs at a given format size.
//! For 8-bit format (256 values): unary ops are fully exhaustive,
//! binary ops check all 65536 pairs.

#[cfg(kani)]
mod kani_proofs {
    use crate::backends::executable::{Exec, UBV, SBV};
    use crate::traits::*;
    use crate::unpacked_float::UnpackedFloat;
    use crate::packing;

    const EW: u64 = 4;
    const SW: u64 = 4;

    fn fmt() -> FPFormat { FPFormat::new(EW, SW) }
    fn pw() -> u64 { 1 + EW + (SW - 1) }
    fn n() -> u64 { 1u64 << pw() }

    fn up(a: u64) -> UnpackedFloat<Exec> {
        packing::unpack::<Exec>(&fmt(), &UBV::new(pw(), a))
    }
    fn pk(u: &UnpackedFloat<Exec>) -> u64 {
        packing::pack::<Exec>(&fmt(), u).contents()
    }

    fn is_nan(v: u64) -> bool {
        let max_exp = (1u64 << EW) - 1;
        let mw = SW - 1;
        ((v >> mw) & max_exp) == max_exp && (v & ((1u64 << mw) - 1)) != 0
    }

    // === Pack/unpack roundtrip ===

    #[kani::proof]
    #[kani::unwind(2)]
    fn pack_unpack_roundtrip() {
        let a: u8 = kani::any();
        let v = a as u64;
        if v < n() {
            let result = pk(&up(v));
            // Non-NaN values must roundtrip exactly
            if !is_nan(v) {
                assert!(result == v, "roundtrip failed for {}", v);
            }
            // NaN values must produce NaN
            if is_nan(v) {
                assert!(is_nan(result), "NaN not preserved for {}", v);
            }
        }
    }

    // === Negate is involutive ===

    #[kani::proof]
    #[kani::unwind(2)]
    fn negate_involutive() {
        let a: u8 = kani::any();
        let v = a as u64;
        if v < n() {
            let ua = up(v);
            let neg1 = crate::sign::negate::<Exec>(&fmt(), &ua);
            let neg2 = crate::sign::negate::<Exec>(&fmt(), &neg1);
            let result = pk(&neg2);
            if !is_nan(v) {
                assert!(result == v, "negate not involutive for {}", v);
            }
        }
    }

    // === Multiply commutativity ===

    #[kani::proof]
    #[kani::unwind(300)]
    fn multiply_commutative() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        if va < n() && vb < n() {
            let rm = RoundingMode::RNE;
            let r1 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &rm, &up(va), &up(vb)));
            let r2 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &rm, &up(vb), &up(va)));
            assert!(
                r1 == r2 || (is_nan(r1) && is_nan(r2)),
                "mul not commutative: {}*{} = {} vs {}", va, vb, r1, r2
            );
        }
    }

    // === Add commutativity ===

    #[kani::proof]
    #[kani::unwind(300)]
    fn add_commutative() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        if va < n() && vb < n() {
            let rm = RoundingMode::RNE;
            let r1 = pk(&crate::add::add::<Exec>(&fmt(), &rm, &up(va), &up(vb), &true));
            let r2 = pk(&crate::add::add::<Exec>(&fmt(), &rm, &up(vb), &up(va), &true));
            assert!(
                r1 == r2 || (is_nan(r1) && is_nan(r2)),
                "add not commutative: {}+{} = {} vs {}", va, vb, r1, r2
            );
        }
    }

    // === Division: a/a == 1 for finite nonzero a ===

    #[kani::proof]
    #[kani::unwind(300)]
    fn div_self_is_one() {
        let a: u8 = kani::any();
        let va = a as u64;
        if va < n() && !is_nan(va) {
            let ua = up(va);
            // Skip zero and inf
            if *ua.get_zero() || *ua.get_inf() { return; }
            let rm = RoundingMode::RNE;
            let result = pk(&crate::divide::divide::<Exec>(&fmt(), &rm, &ua, &ua));
            // 1.0 in this format: sign=0, exp=bias=7, sig=000 → 0_0111_000 = 56
            assert!(result == 56, "a/a != 1 for a={}: got {}", va, result);
        }
    }

    // === Sqrt: non-negative for positive inputs ===

    #[kani::proof]
    #[kani::unwind(300)]
    fn sqrt_non_negative() {
        let a: u8 = kani::any();
        let va = a as u64;
        if va < n() {
            let ua = up(va);
            // Only check positive non-NaN inputs
            if *ua.get_nan() || *ua.get_sign() { return; }
            let rm = RoundingMode::RNE;
            let result = crate::sqrt::sqrt::<Exec>(&fmt(), &rm, &ua);
            assert!(!*result.get_sign() || *result.get_zero(),
                "sqrt of positive gave negative for a={}", va);
            assert!(!*result.get_nan(), "sqrt of positive gave NaN for a={}", va);
        }
    }

    // === NaN propagation ===

    #[kani::proof]
    #[kani::unwind(300)]
    fn nan_propagation() {
        let b: u8 = kani::any();
        let vb = b as u64;
        if vb < n() {
            let fmt = fmt();
            let rm = RoundingMode::RNE;
            let nan = UnpackedFloat::<Exec>::make_nan(&fmt);
            let ub = up(vb);

            // add(NaN, b) is NaN
            let r = pk(&crate::add::add::<Exec>(&fmt, &rm, &nan, &ub, &true));
            assert!(is_nan(r), "add(NaN, {}) not NaN: {}", vb, r);

            // mul(NaN, b) is NaN
            let r = pk(&crate::multiply::multiply::<Exec>(&fmt, &rm, &nan, &ub));
            assert!(is_nan(r), "mul(NaN, {}) not NaN: {}", vb, r);

            // div(NaN, b) is NaN
            let r = pk(&crate::divide::divide::<Exec>(&fmt, &rm, &nan, &ub));
            assert!(is_nan(r), "div(NaN, {}) not NaN: {}", vb, r);

            // div(b, NaN) is NaN
            let r = pk(&crate::divide::divide::<Exec>(&fmt, &rm, &ub, &nan));
            assert!(is_nan(r), "div({}, NaN) not NaN: {}", vb, r);

            // sqrt(NaN) is NaN
            let r = pk(&crate::sqrt::sqrt::<Exec>(&fmt, &rm, &nan));
            assert!(is_nan(r), "sqrt(NaN) not NaN: {}", r);
        }
    }
}

#[cfg(kani)]
mod kani_proofs_10bit {
    use crate::backends::executable::{Exec, UBV};
    use crate::traits::*;
    use crate::unpacked_float::UnpackedFloat;
    use crate::packing;

    const EW: u64 = 5;
    const SW: u64 = 5;
    fn fmt() -> FPFormat { FPFormat::new(EW, SW) }
    fn pw() -> u64 { 1 + EW + (SW - 1) }
    fn n() -> u64 { 1u64 << pw() }
    fn up(a: u64) -> UnpackedFloat<Exec> { packing::unpack::<Exec>(&fmt(), &UBV::new(pw(), a)) }
    fn pk(u: &UnpackedFloat<Exec>) -> u64 { packing::pack::<Exec>(&fmt(), u).contents() }
    fn is_nan(v: u64) -> bool {
        let max_exp = (1u64 << EW) - 1;
        let mw = SW - 1;
        ((v >> mw) & max_exp) == max_exp && (v & ((1u64 << mw) - 1)) != 0
    }

    #[kani::proof]
    #[kani::unwind(12)]
    fn pack_unpack_roundtrip_10bit() {
        let a: u16 = kani::any();
        let v = a as u64;
        if v < n() {
            let result = pk(&up(v));
            if !is_nan(v) { assert!(result == v); }
            if is_nan(v) { assert!(is_nan(result)); }
        }
    }

    #[kani::proof]
    #[kani::unwind(12)]
    fn negate_involutive_10bit() {
        let a: u16 = kani::any();
        let v = a as u64;
        if v < n() {
            let ua = up(v);
            let neg2 = crate::sign::negate::<Exec>(&fmt(), &crate::sign::negate::<Exec>(&fmt(), &ua));
            if !is_nan(v) { assert!(pk(&neg2) == v); }
        }
    }

    #[kani::proof]
    #[kani::unwind(600)]
    fn multiply_commutative_10bit() {
        let a: u16 = kani::any();
        let b: u16 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        if va < n() && vb < n() {
            let rm = RoundingMode::RNE;
            let r1 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &rm, &up(va), &up(vb)));
            let r2 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &rm, &up(vb), &up(va)));
            assert!(r1 == r2 || (is_nan(r1) && is_nan(r2)));
        }
    }
}

#[cfg(kani)]
mod kani_proofs_16bit {
    use crate::backends::executable::{Exec, UBV};
    use crate::traits::*;
    use crate::unpacked_float::UnpackedFloat;
    use crate::packing;

    const EW: u64 = 5;
    const SW: u64 = 11;
    fn fmt() -> FPFormat { FPFormat::new(EW, SW) }
    fn pw() -> u64 { 1 + EW + (SW - 1) }
    fn up(a: u64) -> UnpackedFloat<Exec> { packing::unpack::<Exec>(&fmt(), &UBV::new(pw(), a)) }
    fn pk(u: &UnpackedFloat<Exec>) -> u64 { packing::pack::<Exec>(&fmt(), u).contents() }
    fn is_nan(v: u64) -> bool {
        let max_exp = (1u64 << EW) - 1;
        let mw = SW - 1;
        ((v >> mw) & max_exp) == max_exp && (v & ((1u64 << mw) - 1)) != 0
    }

    #[kani::proof]
    #[kani::unwind(20)]
    fn pack_unpack_roundtrip_16bit() {
        let a: u16 = kani::any();
        let v = a as u64;
        let result = pk(&up(v));
        if !is_nan(v) { assert!(result == v); }
        if is_nan(v) { assert!(is_nan(result)); }
    }

    #[kani::proof]
    #[kani::unwind(20)]
    fn negate_involutive_16bit() {
        let a: u16 = kani::any();
        let v = a as u64;
        let ua = up(v);
        let neg2 = crate::sign::negate::<Exec>(&fmt(), &crate::sign::negate::<Exec>(&fmt(), &ua));
        if !is_nan(v) { assert!(pk(&neg2) == v); }
    }

    #[kani::proof]
    #[kani::unwind(1200)]
    fn multiply_commutative_16bit() {
        let a: u16 = kani::any();
        let b: u16 = kani::any();
        let r1 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &RoundingMode::RNE, &up(a as u64), &up(b as u64)));
        let r2 = pk(&crate::multiply::multiply::<Exec>(&fmt(), &RoundingMode::RNE, &up(b as u64), &up(a as u64)));
        assert!(r1 == r2 || (is_nan(r1) && is_nan(r2)));
    }
}
