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

/// IEEE 754 correctness proofs: compare against Flocq (formally verified) reference.
/// These prove the Rust implementation produces the CORRECT IEEE 754 result,
/// not just self-consistent results.
#[cfg(kani)]
mod kani_ieee754_correctness {
    use crate::backends::executable::{Exec, UBV};
    use crate::traits::*;
    use crate::packing;
    use crate::flocq_tables;

    const EW: u64 = 4;
    const SW: u64 = 4;
    fn fmt() -> FPFormat { FPFormat::new(EW, SW) }
    fn pw() -> u64 { 1 + EW + (SW - 1) }
    fn n() -> usize { 1usize << pw() }
    fn up(a: u64) -> crate::unpacked_float::UnpackedFloat<Exec> {
        packing::unpack::<Exec>(&fmt(), &UBV::new(pw(), a))
    }
    fn pk(u: &crate::unpacked_float::UnpackedFloat<Exec>) -> u16 {
        packing::pack::<Exec>(&fmt(), u).contents() as u16
    }
    fn is_nan(v: u16) -> bool {
        let max_exp = ((1u16 << EW) - 1) as u16;
        let mw = (SW - 1) as u16;
        ((v >> mw) & max_exp) == max_exp && (v & ((1u16 << mw) - 1)) != 0
    }

    /// Multiply matches Flocq for ALL 65536 input pairs (RNE mode).
    #[kani::proof]
    #[kani::unwind(300)]
    fn mul_matches_flocq() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        let result = pk(&crate::multiply::multiply::<Exec>(
            &fmt(), &RoundingMode::RNE, &up(va), &up(vb)));
        let expected = flocq_tables::MUL_RNE[a as usize * n() + b as usize];
        // Allow NaN payload differences
        assert!(result == expected || (is_nan(result) && is_nan(expected)),
            "mul({},{}) = {} expected {}", va, vb, result, expected);
    }

    /// Add matches Flocq for ALL 65536 input pairs (RNE mode).
    #[kani::proof]
    #[kani::unwind(300)]
    fn add_matches_flocq() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        let result = pk(&crate::add::add::<Exec>(
            &fmt(), &RoundingMode::RNE, &up(va), &up(vb), &true));
        let expected = flocq_tables::ADD_RNE[a as usize * n() + b as usize];
        assert!(result == expected || (is_nan(result) && is_nan(expected)),
            "add({},{}) = {} expected {}", va, vb, result, expected);
    }

    /// Div matches Flocq for ALL 65536 input pairs (RNE mode).
    #[kani::proof]
    #[kani::unwind(300)]
    fn div_matches_flocq() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let va = a as u64;
        let vb = b as u64;
        let result = pk(&crate::divide::divide::<Exec>(
            &fmt(), &RoundingMode::RNE, &up(va), &up(vb)));
        let expected = flocq_tables::DIV_RNE[a as usize * n() + b as usize];
        assert!(result == expected || (is_nan(result) && is_nan(expected)),
            "div({},{}) = {} expected {}", va, vb, result, expected);
    }
}

/// Backend correctness: verify the Exec backend's BV operations.
#[cfg(kani)]
mod kani_backend {
    use crate::backends::executable::{UBV, SBV};
    use crate::traits::BitVector;

    #[kani::proof]
    fn extract_append_roundtrip() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let ua = UBV::new(4, a as u64 & 0xF);
        let ub = UBV::new(4, b as u64 & 0xF);
        let combined = ua.append(&ub);
        assert!(combined.width() == 8);
        assert!(combined.extract(7, 4).contents() == ua.contents());
        assert!(combined.extract(3, 0).contents() == ub.contents());
    }

    #[kani::proof]
    fn signed_unsigned_roundtrip() {
        let a: u8 = kani::any();
        let ua = UBV::new(8, a as u64);
        let sa = ua.to_signed();
        let back = sa.to_unsigned();
        assert!(back.contents() == ua.contents());
    }

    #[kani::proof]
    fn extend_contract_identity() {
        let a: u8 = kani::any();
        let ua = UBV::new(6, a as u64 & 0x3F);
        let extended = ua.extend(4);
        assert!(extended.width() == 10);
        let contracted = extended.contract(4);
        assert!(contracted.contents() == ua.contents());
    }

    #[kani::proof]
    fn sign_extend_preserves_value() {
        let a: u8 = kani::any();
        let sa = SBV::new(5, (a as i64) & 0x1F);
        let extended = sa.extend(3);
        assert!(extended.width() == 8);
        assert!(extended.contents() == sa.contents());
    }
}

/// Full IEEE 754 correctness: all operations × all rounding modes vs Flocq.
#[cfg(kani)]
mod kani_full_correctness {
    use crate::backends::executable::{Exec, UBV};
    use crate::traits::*;
    use crate::packing;
    use crate::flocq_tables;

    const EW: u64 = 4;
    const SW: u64 = 4;
    fn fmt() -> FPFormat { FPFormat::new(EW, SW) }
    fn pw() -> u64 { 1 + EW + (SW - 1) }
    fn n() -> usize { 1usize << pw() }
    fn up(a: u64) -> crate::unpacked_float::UnpackedFloat<Exec> {
        packing::unpack::<Exec>(&fmt(), &UBV::new(pw(), a))
    }
    fn pk(u: &crate::unpacked_float::UnpackedFloat<Exec>) -> u16 {
        packing::pack::<Exec>(&fmt(), u).contents() as u16
    }
    fn is_nan(v: u16) -> bool {
        let max_exp = ((1u16 << EW) - 1) as u16;
        let mw = (SW - 1) as u16;
        ((v >> mw) & max_exp) == max_exp && (v & ((1u16 << mw) - 1)) != 0
    }
    fn check(result: u16, expected: u16) -> bool {
        result == expected || (is_nan(result) && is_nan(expected))
    }

    macro_rules! binary_op_proof {
        ($name:ident, $op:ident, $rm:expr, $table:ident) => {
            #[kani::proof]
            #[kani::unwind(300)]
            fn $name() {
                let a: u8 = kani::any();
                let b: u8 = kani::any();
                let result = pk(&crate::$op::$op::<Exec>(
                    &fmt(), &$rm, &up(a as u64), &up(b as u64)));
                assert!(check(result, flocq_tables::$table[a as usize * n() + b as usize]));
            }
        };
    }

    macro_rules! add_proof {
        ($name:ident, $rm:expr, $table:ident) => {
            #[kani::proof]
            #[kani::unwind(300)]
            fn $name() {
                let a: u8 = kani::any();
                let b: u8 = kani::any();
                let result = pk(&crate::add::add::<Exec>(
                    &fmt(), &$rm, &up(a as u64), &up(b as u64), &true));
                assert!(check(result, flocq_tables::$table[a as usize * n() + b as usize]));
            }
        };
    }

    // Multiply × 5 rounding modes
    binary_op_proof!(mul_rne, multiply, RoundingMode::RNE, MUL_RNE);
    binary_op_proof!(mul_rna, multiply, RoundingMode::RNA, MUL_RNA);
    binary_op_proof!(mul_rtp, multiply, RoundingMode::RTP, MUL_RTP);
    binary_op_proof!(mul_rtn, multiply, RoundingMode::RTN, MUL_RTN);
    binary_op_proof!(mul_rtz, multiply, RoundingMode::RTZ, MUL_RTZ);

    // Add × 5 rounding modes
    add_proof!(add_rne, RoundingMode::RNE, ADD_RNE);
    add_proof!(add_rna, RoundingMode::RNA, ADD_RNA);
    add_proof!(add_rtp, RoundingMode::RTP, ADD_RTP);
    add_proof!(add_rtn, RoundingMode::RTN, ADD_RTN);
    add_proof!(add_rtz, RoundingMode::RTZ, ADD_RTZ);

    // Divide × 5 rounding modes
    binary_op_proof!(div_rne, divide, RoundingMode::RNE, DIV_RNE);
    binary_op_proof!(div_rna, divide, RoundingMode::RNA, DIV_RNA);
    binary_op_proof!(div_rtp, divide, RoundingMode::RTP, DIV_RTP);
    binary_op_proof!(div_rtn, divide, RoundingMode::RTN, DIV_RTN);
    binary_op_proof!(div_rtz, divide, RoundingMode::RTZ, DIV_RTZ);

    // Sqrt × 5 rounding modes
    macro_rules! sqrt_proof {
        ($name:ident, $rm:expr, $table:ident) => {
            #[kani::proof]
            #[kani::unwind(300)]
            fn $name() {
                let a: u8 = kani::any();
                let result = pk(&crate::sqrt::sqrt::<Exec>(&fmt(), &$rm, &up(a as u64)));
                assert!(check(result, flocq_tables::$table[a as usize]));
            }
        };
    }
    sqrt_proof!(sqrt_rne, RoundingMode::RNE, SQRT_RNE);
    sqrt_proof!(sqrt_rna, RoundingMode::RNA, SQRT_RNA);
    sqrt_proof!(sqrt_rtp, RoundingMode::RTP, SQRT_RTP);
    sqrt_proof!(sqrt_rtn, RoundingMode::RTN, SQRT_RTN);
    sqrt_proof!(sqrt_rtz, RoundingMode::RTZ, SQRT_RTZ);

    // Remainder
    #[kani::proof]
    #[kani::unwind(300)]
    fn rem_correct() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let result = pk(&crate::remainder::remainder::<Exec>(&fmt(), &up(a as u64), &up(b as u64)));
        assert!(check(result, flocq_tables::REM[a as usize * n() + b as usize]));
    }
}

/// Sqrt invariant verification
#[cfg(kani)]
mod kani_sqrt_invariants {
    use crate::backends::executable::{Exec, UBV};
    use crate::traits::*;
    use crate::packing;
    use crate::operations::*;

    fn fmt8() -> FPFormat { FPFormat::new(4, 4) }
    fn fmt10() -> FPFormat { FPFormat::new(5, 5) }
    fn up(fmt: &FPFormat, a: u64) -> crate::unpacked_float::UnpackedFloat<Exec> {
        packing::unpack::<Exec>(fmt, &UBV::new(1 + fmt.exponent_width() + fmt.packed_significand_width(), a))
    }

    fn check_sqrt_invariants(fmt: &FPFormat, a: u64) {
        let uf = up(fmt, a);
        // Only check normal/subnormal positive (not NaN, Inf, zero, negative)
        if *uf.get_nan() || *uf.get_inf() || *uf.get_zero() || *uf.get_sign() { return; }

        let exp = uf.get_exponent();
        let exp_width = exp.width();
        let exp_even = (exp.clone() & <Exec as Backend>::SBV::one(exp_width)).is_all_zeros();

        let aligned_sig = conditional_left_shift_one::<Exec>(
            &!exp_even,
            &uf.get_significand().extend(1).append(&UBV::zero(1)),
        );

        let sqrtd = fixed_point_sqrt::<Exec>(&aligned_sig);
        let res_width = sqrtd.result.width();
        let top_bit = sqrtd.result.extract(res_width - 1, res_width - 1);
        let guard_bit = sqrtd.result.extract(0, 0);

        // Invariant 1: top bit is always 1
        assert!(top_bit.contents() == 1, "top bit not set for a={}", a);

        // Invariant 2: guard=1 implies remainder!=0
        if guard_bit.contents() == 1 {
            assert!(sqrtd.remainder_bit, "guard=1 but remainder=0 for a={}", a);
        }
    }

    #[kani::proof]
    #[kani::unwind(300)]
    fn sqrt_invariants_8bit() {
        let a: u8 = kani::any();
        check_sqrt_invariants(&fmt8(), a as u64);
    }

    #[kani::proof]
    #[kani::unwind(600)]
    fn sqrt_invariants_10bit() {
        let a: u16 = kani::any();
        kani::assume(a < 1024);
        check_sqrt_invariants(&fmt10(), a as u64);
    }

    // Claim 4: subnormal results — verify which formats can produce them
    #[kani::proof]
    #[kani::unwind(300)]
    fn sqrt_subnormal_check_8bit() {
        let a: u8 = kani::any();
        let fmt = fmt8();
        let uf = up(&fmt, a as u64);
        if *uf.get_nan() || *uf.get_inf() || *uf.get_zero() || *uf.get_sign() { return; }
        let result = crate::sqrt::sqrt::<Exec>(&fmt, &RoundingMode::RNE, &uf);
        let packed = packing::pack::<Exec>(&fmt, &result);
        let pw = packed.width();
        let sw = fmt.packed_significand_width();
        let exp_bits = packed.extract(pw - 2, sw).contents();
        // Check if result is subnormal (exponent field = 0, significand != 0)
        if exp_bits == 0 && packed.extract(sw - 1, 0).contents() != 0 {
            // This format CAN produce subnormal sqrt results
            // For (4,4): p = 2^3 - 1 = 7, s = 4, s < 2^(e-1) = 8, so should NOT
            kani::assert(false, "subnormal sqrt result found");
        }
    }
}
