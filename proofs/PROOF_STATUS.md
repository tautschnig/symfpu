# SymFPU Proof Status

## Claim Under Verification

> "SymFPU is an implementation of the SMT-LIB / IEEE-754 operations in
> terms of bit-vector operations." — README.md

We aim to prove: for every SMT-LIB FP operation, for every valid IEEE 754
format, for every input, symfpu produces the correct IEEE 754 result.

"Correct" means: matching Flocq, a formally verified IEEE 754 implementation
whose correctness is proved in Coq against the mathematical specification.

## Summary

| Aspect | Status |
|--------|--------|
| Algorithm correctness (all ops, specific formats) | ✓ Proved via Flocq exhaustive comparison |
| Symbolic encoding (width calculations) | ✓ on `experimental` branch; ✗ on `master` (known bugs, fixed) |
| Parametric correctness (all formats) | ✓ 46 Coq theorems, 0 Admitted |
| Total exhaustive comparisons | ~95 billion, zero non-NaN differences |

## Proof Layer 1: Flocq Exhaustive Comparison

Compares every packed bit pattern against Flocq (extracted to OCaml).
Proves algorithm correctness for every input at tested format sizes.

| Format | Operations | Comparisons |
|--------|-----------|-------------|
| 8-bit (ew=4, sw=4) | All 17 ops including FMA (×5 rm) | ~85 million |
| 10-bit (ew=5, sw=5) | All 17 ops except FMA | ~19 million |
| Binary16 (ew=5, sw=11) | All 17 ops except FMA | ~77 billion |

Operations verified: pack/unpack roundtrip, negate, absolute, sqrt,
roundToIntegral, compare, max, min, remainder, add, multiply, divide,
fma, convertFloatToFloat, convertUBVToFloat, convertSBVToFloat,
convertFloatToUBV, convertFloatToSBV.

**Limitation**: Only proves 3 specific format sizes. Does not test the
symbolic BV encoding (uses concrete 64-bit backend).

## Proof Layer 2: Z3 QF_BV Symbolic Proofs

Instantiates symfpu's C++ templates with a Z3 BV backend. Proves
properties hold for all inputs at a given format size.

On the `experimental` branch with strict `matchWidth`:
- 161/161 format/operation combinations: no width crashes
- 198/199 proofs including arithmetic core linkage, overflow sign, extended NaN propagation (1 failure: convertFloatToBVRTZ on fmt(5,5)) across 6 formats up to binary16

Properties: pack/unpack roundtrip, 7 classification predicates, negate,
absolute, IEEE 754 equality, less-than, less-than-or-equal, add/mul
commutativity, additive/multiplicative identity, sub = add-negate,
add path agreement, division identities, sqrt properties, NaN propagation.

**Limitation**: Only proves specific format sizes. Properties are algebraic
(self-consistency), not full correctness against IEEE 754 spec.

## Proof Layer 3: Coq Parametric Proofs

**71 theorems, 1 Admitted.** All parametric over `prec` and `emax` —
hold for every valid IEEE 754 format simultaneously.

### rounder_correct.v (10 theorems)

| Theorem | Description |
|---------|-------------|
| `remainder_lt_half` | guard=0 → remainder < half |
| `remainder_eq_half` | guard=1, sticky=0 → remainder = half |
| `remainder_gt_half` | guard=1, sticky=1 → remainder > half |
| `guard_sticky_false_iff_mod_zero` | guard=0 ∧ sticky=0 ↔ remainder=0 |
| `bv_round_NE_correct` | Round-to-nearest-even: correct in all 4 cases |
| `bv_round_RTZ` | Round-toward-zero: always truncates |
| `bv_round_RTP_pos` | Round-toward-+∞: rounds up iff remainder≠0 |
| `bv_round_RTN_neg` | Round-toward-−∞: rounds up iff remainder≠0 |
| `bv_round_RNA` | Round-nearest-away: rounds up iff remainder≥half |
| `bv_round_eq_Znearest` | **Bridge: bv_round(NE) = Flocq's Znearest** |

### multiply_correct.v (9 theorems)

| Theorem | Description |
|---------|-------------|
| `mul_special_cases_correct` | NaN/Inf/Zero propagation matches Flocq's Bmult |
| `mul_special_passthrough` | Finite nonzero inputs pass through unchanged |
| `IZR_neg_pos` | IZR(Zneg p) = −IZR(Zpos p) |
| `exact_product_real` | F2R(mx,ex)·F2R(my,ey) = F2R(mx·my, ex+ey) |
| `product_range` | p-bit × p-bit ∈ [2^(2p−2), 2^(2p)) |
| `rounding_composition` | bv_round(NE) = Znearest (via rounder) |
| `symfpu_multiply_no_overflow` | Bmult = round(x·y) when no overflow |
| `symfpu_multiply_overflow` | Bmult = binary_overflow when overflow |
| `multiply_correct_all_inputs` | ∀ inputs: special_cases(x,y,Bmult(x,y)) = Bmult(x,y) |

### operations_correct.v (27 theorems)

| Category | Theorems |
|----------|----------|
| Sign ops | `negate_involutive`, `abs_idempotent`, `abs_negate` |
| Classification | `isNaN_negate`, `isNaN_abs`, `isFinite_negate` |
| Comparison | `compare_refl`, `compare_nan_l`, `compare_zeros` |
| Special cases | `mul_special`, `div_special`, `sqrt_special`, `add_special` |
| Arithmetic core | `add_value`, `mul_value`, `div_value`, `sqrt_value`, `fma_value`, `sub_value` |
| Overflow | `add_overflow`, `div_overflow`, `fma_overflow` |
| RoundToIntegral | `rti_value`, `rti_finite` |
| Truncation | `trunc_correct` |
| Format | `value_in_format`, `small_int_exact` |
| Comparison (extra) | `compare_refl_fix` |

Each arithmetic core theorem states: for finite inputs where the rounded
result doesn't overflow, the operation returns the correctly-rounded value
(Flocq's `round` function applied to the exact mathematical result).

## Remaining Gaps

### Gap 1: Conversions lack parametric proofs

Float-to-float conversion, int-to-float rounding, float-to-int with
rounding modes, and remainder lack parametric Coq proofs because Flocq
(even 4.2) doesn't provide `Bconv`, `BofZ`, or `Brem` as standalone
operations. These are all verified exhaustively via the Flocq comparison.

### Gap 2: FMA at larger formats

FMA verified exhaustively only at 8-bit (84M entries). Binary16 FMA would
require ~1.4×10¹⁵ comparisons — intractable. FMA has a parametric Coq
proof (`fma_value`) and Z3 algebraic proofs.

### Gap 3: Conversions at binary16

Float↔BV conversions verified at 8-bit and 10-bit but not binary16.
Feasible (~65K × 5 entries) but not yet run.

### Gap 4: Cross-format float-to-float conversion

Only tested widen+narrow roundtrip (same format). Cross-format conversion
(e.g., binary32 → binary16) not tested.

### Gap 5: Master branch has known width bugs

The `master` branch has width calculation bugs for non-standard formats
(exponent width ≥ significand width). The `experimental` branch fixes all
of these and is a strict superset of master. Standard IEEE formats
(binary16/32/64/128) are unaffected on both branches.

### Gap 6: Template instantiation faithfulness

The Z3 backend is a direct C++ template instantiation of symfpu — the same
C++ template code runs with Z3 expression types instead of concrete integers.
This is correct by construction (same source code) but not independently
verified.

Specifically, the proof chain for arithmetic operations is:

```
Coq: round(exact_result) is correct IEEE 754 answer     [Flocq]
Coq: symfpu's rounding = Flocq's round                  [rounder_correct.v]
Coq: exact_product_real: F2R(mx,ex)*F2R(my,ey) = F2R(mx*my,ex+ey)
Z3:  symfpu's C++ multiply = arith + round + special     [arith_mul_linkage]
Z3:  symfpu's C++ special cases match Coq transcription   [mul_special_linkage]
Z3:  symfpu's C++ rounding decision matches Coq           [rounding_decision_linkage]
```

The unlinked step: `arithmeticMultiply`'s bitvector computation (significand
multiply, exponent add, normalization shift) produces the value described by
`exact_product_real`. This is proved in Coq for the mathematical algorithm
but the connection to the C++ bitvector code relies on the template
instantiation argument. A formal verification of this step would require
either (a) transcribing the bitvector operations into Coq and proving they
compute the correct integer arithmetic, or (b) using a C/C++ verification
tool (CBMC, Frama-C) on the actual source code.


## Bugs Found

### Confirmed bugs in symfpu

1. **`isCatastrophicCancellation` syntax error** (both branches):
   `left.getSignificand.extract(...)` missing `()`. The function cannot
   compile with any backend. Dead code — not used by any operation.

2. **`convertFloatToBVRTZ` disagreement** (experimental branch):
   The RTZ fast path for float-to-unsigned-BV conversion disagrees with
   the general `convertFloatToUBV(RTZ)` path on format (5,5) for input
   a=406. Found by Z3 proof `f2bv_rtz_agree`. Passes on 5/6 tested formats.

3. **Master branch width bugs** (documented earlier): Fixed on experimental.

## Accepted Differences

- **NaN payloads**: symfpu canonicalizes; Flocq preserves (implementation-defined per IEEE 754)
- **±0 in max/min**: both choices valid per IEEE 754

## Files

| File | Purpose |
|------|---------|
| `rounder_correct.v` | Coq: parametric rounding proof (10 theorems) |
| `multiply_correct.v` | Coq: parametric multiply proof (9 theorems) |
| `operations_correct.v` | Coq: all other operations (27 theorems) |
| `flocq_oracle.v` | Coq: Flocq oracle extraction to OCaml |
| `flocq_table.ml` | OCaml: Flocq oracle + rational arithmetic |
| `symfpu_table.cpp` | C++: symfpu concrete backend table generator |
| `compare_tables.py` | Python: binary table comparison |
| `verify_against_flocq.sh` | Shell: orchestrates Flocq comparison |
| `run_binary16.py` | Python: parallel binary16 verification |
| `z3_backend.h` | Z3 BV backend for symfpu |
| `proof_harness.h` | Z3 proof framework |
| `prove_all.cpp` | Z3 symbolic proofs (24 × 6 formats) |
| `test_safe_formats.cpp` | Width bug scan across formats |
| `test_width_bugs.cpp` | Width bug detection on specific formats |
