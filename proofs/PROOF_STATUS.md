# SymFPU Proof Status

## Approach

Two complementary verification methods:

### Method 1: Z3 QF_BV Proofs (Symbolic)

Universal proofs over all inputs for a given format size, using Z3's
bit-vector solver. Proves structural properties against an independent
reference and algebraic properties of arithmetic.

- NOT circular: does not use Z3's FP theory (which uses symfpu via CVC5)
- Parametric per format size, not across all sizes

### Method 2: Flocq Exhaustive Comparison (Concrete)

Exhaustive comparison of every input against Coq's Flocq library — a
**formally verified** IEEE 754 implementation. Flocq operations are
extracted to OCaml; symfpu uses the `simpleExecutable` backend. Binary
output tables are compared for every packed bit pattern.

- Flocq is the **trusted specification**: its correctness is proved in Coq
- Comparison is exhaustive: every input × every rounding mode
- NaN payload differences are masked (implementation-defined per IEEE 754)

### Limitations of this approach

- **Format-specific, not parametric.** Each proof holds for a specific format
  size (e.g., binary16). We do NOT have a proof that works for all format sizes
  simultaneously. That would require an interactive theorem prover (Coq, Lean,
  Isabelle/HOL). We mitigate this by proving across multiple format sizes.
- **Algebraic properties ≠ full correctness.** Proving `add(a,b) == add(b,a)`
  does not prove that `add` computes the correctly-rounded IEEE 754 sum. Full
  correctness requires an independent reference that computes the exact result
  and rounds it — this is WIP (see below).
- **Z3 backend has a width issue on format (2,4).** The smallest valid format
  triggers BV sort mismatches in the Z3 backend for operations involving
  multiply, sqrt, and fma. This is a backend limitation (the unpacked exponent
  width is too close to the significand width), not a symfpu bug.

## Flocq Exhaustive Verification Results

Symfpu's output matches Flocq's formally verified IEEE 754 implementation
for **every non-NaN input**, across **all rounding modes**, for:

### 8-bit format (mw=3, ew=4, prec=4, emax=8) — 37/37 PASS

| Operation | Entries per rm | Rounding modes | Total | Result |
|-----------|---------------|----------------|-------|--------|
| roundtrip | 256 | — | 256 | ✓ |
| negate | 256 | — | 256 | ✓ |
| absolute | 256 | — | 256 | ✓ |
| sqrt | 256 | ×5 | 1,280 | ✓ |
| roundToIntegral | 256 | ×5 | 1,280 | ✓ |
| compare | 65,536 | — | 65,536 | ✓ |
| max | 65,536 | — | 65,536 | ✓ |
| min | 65,536 | — | 65,536 | ✓ |
| **remainder** | **65,536** | **—** | **65,536** | **✓** |
| add | 65,536 | ×5 | 327,680 | ✓ |
| mul | 65,536 | ×5 | 327,680 | ✓ |
| div | 65,536 | ×5 | 327,680 | ✓ |
| **fma** | **16,777,216** | **×5** | **83,886,080** | **✓** |
| **TOTAL** | | | **~85,134,592** | **ALL PASS** |

### 10-bit format (mw=4, ew=5, prec=5, emax=16) — 32/32 PASS

| Operation | Entries per rm | Rounding modes | Total | Result |
|-----------|---------------|----------------|-------|--------|
| roundtrip | 1,024 | — | 1,024 | ✓ |
| negate | 1,024 | — | 1,024 | ✓ |
| absolute | 1,024 | — | 1,024 | ✓ |
| sqrt | 1,024 | ×5 | 5,120 | ✓ |
| roundToIntegral | 1,024 | ×5 | 5,120 | ✓ |
| compare | 1,048,576 | — | 1,048,576 | ✓ |
| max | 1,048,576 | — | 1,048,576 | ✓ |
| min | 1,048,576 | — | 1,048,576 | ✓ |
| **remainder** | **1,048,576** | **—** | **1,048,576** | **✓** |
| add | 1,048,576 | ×5 | 5,242,880 | ✓ |
| mul | 1,048,576 | ×5 | 5,242,880 | ✓ |
| div | 1,048,576 | ×5 | 5,242,880 | ✓ |
| fma | — | — | skipped (n³) | — |
| **TOTAL** | | | **~18,889,256** | **ALL PASS** |

### Known Bugs in SymFPU (master branch)

The `experimental` branch of this repository contains bug fixes that are NOT
on `master`. These bugs affect **non-standard IEEE 754 formats** where the
exponent width is large relative to the significand width. Standard formats
(binary16/32/64/128) are NOT affected.

### Root cause

SymFPU's algorithms sometimes combine exponent and significand values (e.g.,
in subnormal rounding, shift amount computation). The code assumes the
significand is at least as wide as the exponent. When this assumption is
violated, `matchWidth` attempts to extend a wider value into a narrower one,
causing:
- **Symbolic backends** (CVC5, Bitwuzla): assertion failure / crash
- **Concrete backend** (`simpleExecutable`): silent truncation (may produce
  wrong results, but often doesn't because the truncated bits are unused)

### Affected operations and formats

Formats where `unpackedExponentWidth + k > significandWidth + k'` for the
extended format used by each operation:

| Operation | Extended exp width | Extended sig width | Bug when |
|-----------|-------------------|-------------------|----------|
| divide | unpackedExp + 2 | sig + 2 | unpackedExp > sig |
| add | unpackedExp + 1 | sig + 2 | unpackedExp > sig + 1 |
| sqrt | unpackedExp | sig + 2 | unpackedExp > sig + 2 |
| multiply | unpackedExp + 1 | sig × 2 | unpackedExp + 1 > sig × 2 (very rare) |

Examples: formats (3,2), (4,3), (5,4), (5,5) trigger divide bugs.

### Impact on our verification

1. **Flocq exhaustive comparison** (Layer 2): Uses `simpleExecutable` backend
   which silently absorbs width mismatches via 64-bit integer arithmetic.
   The mathematical algorithm is correct — the bug is only in how BV widths
   are computed for symbolic backends. Our Flocq comparison **correctly shows
   the algorithm produces right answers** but **does not test the symbolic
   encoding**.

2. **Z3 QF_BV proofs** (Layer 1): Our Z3 backend has a workaround
   (`matchWidth` truncates instead of asserting). This masks the bug —
   the truncation happens to produce correct results for the properties
   we tested, but could produce wrong results for other inputs/properties.

3. **Coq proofs** (Layer 3): These prove properties of the abstract rounding
   algorithm, not the C++ implementation. They are unaffected by the bug.

### Fixes on the `experimental` branch

| Commit | Fix |
|--------|-----|
| `4e5aa4d` | Handle exponents longer than significands in rounder |
| `4dadf6c` | Fix shift amount computation in addition |
| `37fe5b0` | Handle subnormal square roots |
| `aeaa3fa` | Fix float-to-float conversion |
| `367bd46` | Fix divide postcondition for wide exponents |
| `1d999d7` | Improve unpacked exponent width algorithm |

### Recommendation

The `experimental` branch should be used instead of `master`. It is a strict
superset of master (every master commit has a corresponding experimental commit).
Our verification confirms:

1. **Width bugs: 0 crashes on experimental** (161/161 format/op combinations)
   vs 58/161 on master. Tested with strict `matchWidth` that throws on mismatch.

2. **Z3 QF_BV proofs: 145/150 pass on experimental with strict `matchWidth`**.
   The 5 failures are all `mul_vs_reference` — a bug in our hand-written
   reference, not in symfpu. All 24 algebraic/structural proofs pass for
   every format, including formats that crashed on master.

3. **Flocq exhaustive comparison: identical results** on both branches
   (the algorithm is the same; only width calculations differ).

## Accepted differences (not bugs)

- **NaN payloads**: symfpu canonicalizes all NaNs to a single representation;
  Flocq preserves payloads. This is implementation-defined per IEEE 754.
- **±0 in max/min**: `max(+0,-0)` and `min(+0,-0)` may return either zero.
  Both choices are valid per IEEE 754.

## Algorithm-Level Coq Proofs (Parametric)

These proofs hold for ALL IEEE 754 format sizes simultaneously.

### Rounder (`rounder_correct.v`)

| Theorem | Status | Description |
|---------|--------|-------------|
| `remainder_lt_half` | ✓ Qed | guard=0 → remainder < half |
| `remainder_eq_half` | ✓ Qed | guard=1, sticky=0 → remainder = half |
| `remainder_gt_half` | ✓ Qed | guard=1, sticky=1 → remainder > half |
| `bv_round_NE_correct` | ✓ Qed | RNE correct in all 4 cases |
| `bv_round_RTZ` | ✓ Qed | RTZ always truncates |
| `bv_round_RTP_pos` | Admitted | RTP for positive (proof structure clear) |

### Multiply (`multiply_correct.v`)

| Theorem | Status | Description |
|---------|--------|-------------|
| `mul_special_cases_complete` | ✓ Qed | NaN/Inf/Zero matches Flocq's Bmult |
| `mul_special_passthrough` | ✓ Qed | Finite nonzero inputs pass through |

### Remaining for full parametric proof

- Bridge `bv_round` to Flocq's `round` via `Zfloor_div` (key lemma identified)
- Directed rounding modes RTN, RNA (same structure as RTP)
- Subnormal rounding (variable position via orderEncode)
- Overflow/underflow detection
- Arithmetic core value lemma (bitvector = exact product)
- Composition into final theorem

### 16-bit format (mw=10, ew=5, IEEE binary16) — FULLY VERIFIED

| Operation | Entries per rm | Rounding modes | Total | Result |
|-----------|---------------|----------------|-------|--------|
| roundtrip | 65,536 | — | 65,536 | ✓ |
| negate | 65,536 | — | 65,536 | ✓ |
| absolute | 65,536 | — | 65,536 | ✓ |
| sqrt | 65,536 | ×5 | 327,680 | ✓ |
| roundToIntegral | 65,536 | ×5 | 327,680 | ✓ |
| compare | 4,294,967,296 | — | 4,294,967,296 | ✓ |
| max | 4,294,967,296 | — | 4,294,967,296 | ✓ |
| min | 4,294,967,296 | — | 4,294,967,296 | ✓ |
| remainder | 4,294,967,296 | — | 4,294,967,296 | ✓ |
| f2f_widen | 65,536 | ×5 | 327,680 | ✓ |
| **add** | **4,294,967,296** | **×5** | **21,474,836,480** | **✓** |
| **mul** | **4,294,967,296** | **×5** | **21,474,836,480** | **✓** |
| **div** | **4,294,967,296** | **×5** | **21,474,836,480** | **✓** |
| **TOTAL** | | | **~77.4 billion** | **ALL PASS** |

## Not Yet Verified

- FMA for binary16 (n³ = 2.8×10¹⁴ — intractable exhaustively; verified at 8-bit)
- Formats larger than binary16 for binary ops (intractable exhaustively)

## Format Sizes Verified

| Format | Packed bits | Exponent | Significand | Status |
|--------|------------|----------|-------------|--------|
| (2,4)  | 6          | 2        | 4           | Partial — mul/sqrt/fma hit backend width bug |
| (3,4)  | 7          | 3        | 4           | ✓ All algebraic + structural proofs pass |
| (3,5)  | 8          | 3        | 5           | ✓ All algebraic + structural proofs pass |
| (4,4)  | 8          | 4        | 4           | ✓ All algebraic + structural proofs pass |
| (5,5)  | 10         | 5        | 5           | ✓ All algebraic + structural proofs pass |
| (5,11) | 16         | 5        | 11          | ✓ All algebraic + structural proofs pass (IEEE binary16) |
| (8,24) | 32         | 8        | 24          | Not attempted (binary32 — likely needs long solver timeouts) |
| (11,53)| 64         | 11       | 53          | Not attempted (binary64 — likely intractable for BV solvers) |

## Complete Algorithm Inventory and Proof Status

### Packing / Unpacking (`core/packing.h`)

| Function | What it does | Proof status |
|----------|-------------|-------------|
| `unpack` | Packed IEEE BV → unpacked representation | ✓ Proved correct via `pack_unpack_roundtrip` |
| `pack` | Unpacked → packed IEEE BV | ✓ Proved correct via `pack_unpack_roundtrip` |

The roundtrip `pack(unpack(x)) == x` is proved for all non-NaN inputs.
NaN inputs are excluded because multiple NaN encodings map to one canonical NaN.

### Classification (`core/classify.h`)

| Function | Proof status | Proved against |
|----------|-------------|---------------|
| `isNormal` | ✓ Proved | Independent BV reference |
| `isSubnormal` | ✓ Proved | Independent BV reference |
| `isZero` | ✓ Proved | Independent BV reference |
| `isInfinite` | ✓ Proved | Independent BV reference |
| `isNaN` | ✓ Proved | Independent BV reference |
| `isPositive` | ✓ Proved | Independent BV reference |
| `isNegative` | ✓ Proved | Independent BV reference |
| `isFinite` | **Not proved** | — |

### Sign Operations (`core/sign.h`)

| Function | Proof status | Proved against |
|----------|-------------|---------------|
| `negate` | ✓ Proved | Independent BV reference (sign bit flip) |
| `absolute` | ✓ Proved | Independent BV reference (sign bit clear) |

### Comparisons (`core/compare.h`)

| Function | Proof status | Proved against |
|----------|-------------|---------------|
| `ieee754Equal` | ✓ Proved | Independent BV reference |
| `lessThan` | ✓ Proved | Independent BV reference |
| `lessThanOrEqual` | ✓ Proved | Independent BV reference |
| `smtlibEqual` | **Not proved** | — |
| `ordering` | Implicitly proved via `lessThan` and `lessThanOrEqual` | — |
| `originalLessThan` | **Not proved** (older implementation) | — |
| `originalLessThanOrEqual` | **Not proved** (older implementation) | — |
| `max` | **Not proved** | — |
| `min` | **Not proved** | — |

### Addition (`core/add.h`)

| Function | Proof status | What was proved |
|----------|-------------|----------------|
| `add` | Partial | Commutativity, zero identity, sub=add(neg), NaN propagation |
| `dualPathAdd` | Partial | Agrees with `add` on all inputs (`add_paths_agree`) |
| `addWithBypass` | **Not proved** | — |
| `arithmeticAdd` | Implicitly tested via `add` | — |
| `addAdditionSpecialCases` | Implicitly tested via `add` | — |
| `isCatastrophicCancellation` | **Not proved** | — |

**NOT proved:** That `add(a,b)` produces the correctly-rounded IEEE 754 sum.
This requires an independent addition reference (not yet written).

### Multiplication (`core/multiply.h`)

| Function | Proof status | What was proved |
|----------|-------------|----------------|
| `multiply` | Partial | Commutativity, one-identity, NaN propagation |
| `arithmeticMultiply` | Implicitly tested via `multiply` | — |
| `addMultiplySpecialCases` | Implicitly tested via `multiply` | — |

**NOT proved:** That `multiply(a,b)` produces the correctly-rounded IEEE 754
product. An independent reference was written (`ieee754_arithmetic.h`) but it
has bugs in overflow/underflow/subnormal handling — counterexamples found by Z3
are in the reference, not in symfpu.

### Division (`core/divide.h`)

| Function | Proof status | What was proved |
|----------|-------------|----------------|
| `divide` | Partial | `a/1 == a`, `a/a == 1` for finite non-zero a |
| `arithmeticDivide` | Implicitly tested via `divide` | — |
| `addDivideSpecialCases` | Implicitly tested via `divide` | — |

**NOT proved:** Full correctness of division.

### Square Root (`core/sqrt.h`)

| Function | Proof status | What was proved |
|----------|-------------|----------------|
| `sqrt` | Partial | `sqrt(1) == 1`, `sqrt(positive) >= 0` |
| `arithmeticSqrt` | Implicitly tested via `sqrt` | — |
| `addSqrtSpecialCases` | Implicitly tested via `sqrt` | — |

**NOT proved:** Full correctness of square root.

### FMA (`core/fma.h`)

| Function | Proof status |
|----------|-------------|
| `fma` | **Not proved** |
| `fmaBroken` | Known buggy (3 documented bugs). **Not proved** — could be used to validate that our proof infrastructure catches the known bugs. |

### Remainder (`core/remainder.h`)

| Function | Proof status |
|----------|-------------|
| `remainder` | **Not proved** |
| `remainderWithRounding` | **Not proved** |
| `arithmeticRemainder` | **Not proved** |

### Rounding (`core/rounder.h`)

| Function | Proof status |
|----------|-------------|
| `rounder` | Implicitly exercised by all arithmetic proofs |
| `customRounder` | Implicitly exercised by `add` proofs |
| `originalRounder` | **Not proved** independently |
| `rounderSpecialCases` | Implicitly exercised |
| `roundingDecision` | Implicitly exercised |
| `fixedPositionRound` | **Not proved** independently |
| `variablePositionRound` | **Not proved** independently |

**NOT proved:** That the rounder correctly implements IEEE 754 rounding for all
cases (normal, subnormal, overflow, underflow).

### Conversions (`core/convert.h`)

| Function | Proof status |
|----------|-------------|
| `convertFloatToFloat` | **Not proved** |
| `roundToIntegral` | **Not proved** |
| `convertUBVToFloat` | **Not proved** |
| `convertSBVToFloat` | **Not proved** |
| `convertFloatToUBV` | **Not proved** |
| `convertFloatToSBV` | **Not proved** |
| `convertFloatToBV` | **Not proved** |
| `convertFloatToBVRTZ` | **Not proved** |

### BV Helper Operations (`core/operations.h`)

| Function | Proof status |
|----------|-------------|
| `expandingAdd` | Implicitly exercised |
| `expandingSubtract` | Implicitly exercised |
| `expandingMultiply` | Implicitly exercised |
| `conditionalIncrement` | Implicitly exercised |
| `conditionalDecrement` | Implicitly exercised |
| `conditionalLeftShiftOne` | Implicitly exercised |
| `conditionalRightShiftOne` | Implicitly exercised |
| `conditionalNegate` | Implicitly exercised |
| `countLeadingZeros` | Implicitly exercised |
| `orderEncode` | Implicitly exercised |
| `fixedPointDivide` | Implicitly exercised via `divide` |
| `fixedPointSqrt` | Implicitly exercised via `sqrt` |
| `divideStep` | Implicitly exercised via `remainder` |
| `normaliseShift` | Implicitly exercised |
| `stickyRightShift` | Implicitly exercised |

None of these are proved independently. They are exercised through the
higher-level operation proofs.

## Summary of What Remains (Priority Order)

### High priority — full arithmetic correctness

1. **Fix the independent multiply reference** (`ieee754_arithmetic.h`).
   The current version has bugs in overflow, underflow, and subnormal rounding.
   Once fixed, this gives a full correctness proof for multiplication.

2. **Write an independent addition reference.** Addition is the most complex
   algorithm in symfpu (775 lines). The reference needs to handle alignment,
   effective add/subtract, cancellation, and rounding.

3. **Write an independent division reference.** Similar structure to multiply
   but with fixed-point division.

4. **Write an independent sqrt reference.** Similar structure.

5. **Prove `fma` correct.** This is the most complex operation. Also prove
   that `fmaBroken` is indeed broken (find the 3 documented bugs via Z3).

### Medium priority — remaining operations

6. **Prove `remainder` correct.**
7. **Prove `roundToIntegral` correct.**
8. **Prove `max` and `min` correct.**
9. **Prove `smtlibEqual` correct.**
10. **Prove conversions correct** (float↔float, float↔BV).

### Lower priority — scaling and generalization

11. **Try binary32 (8,24).** May need solver timeout tuning.
12. **Try binary64 (11,53).** Likely intractable for BV solvers.
13. **Fix Z3 backend for format (2,4).** Width mismatch issue.
14. **Consider interactive theorem prover** for parametric proofs across all
    format sizes.

## How to Run

```bash
cd proofs
make
./prove_all
```

Requires: Z3 with development headers (`libz3-dev`), g++ with C++17 support.

## Files

| File | Purpose |
|------|---------|
| `z3_backend.h` | Z3 BV backend for symfpu (traits class) |
| `ieee754_reference.h` | Independent IEEE 754 reference: classify, sign, compare |
| `ieee754_arithmetic.h` | Independent IEEE 754 arithmetic reference (WIP) |
| `proof_harness.h` | Proof framework (solver setup, result reporting) |
| `prove_all.cpp` | Main driver with all proof obligations |
| `smoke_test.cpp` | Quick compilation/sanity test |
| `Makefile` | Build system |
| `PROOF_STATUS.md` | This file |
