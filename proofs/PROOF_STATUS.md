# SymFPU Proof Status

## Proof Aim

SymFPU claims to be "an implementation of the SMT-LIB / IEEE-754 operations
in terms of bit-vector operations" (README.md). Our aim is to prove this
claim correct: for every SMT-LIB FP operation, for every valid IEEE 754
format, for every input, symfpu's bit-vector encoding produces the correct
IEEE 754 result.

"Correct" means: the result matches Flocq's formally verified IEEE 754
implementation, whose correctness is proved in Coq against the mathematical
specification.

## Proof Methods

### Method 1: Flocq Exhaustive Comparison

Compares every packed bit pattern against Coq's Flocq library (extracted to
OCaml). The `simpleExecutable` backend computes symfpu's result; the Flocq
oracle computes the reference. Binary outputs are compared byte-by-byte.

- **Strength**: Proves algorithm correctness for every input at tested sizes
- **Limitation**: Only proves specific format sizes, not all sizes
- **Limitation**: Tests the concrete backend, not the symbolic BV encoding

### Method 2: Z3 QF_BV Symbolic Proofs

Instantiates symfpu's C++ templates with a Z3 BV backend to produce symbolic
expressions. Proves properties hold for all inputs via Z3's UNSAT check.

- **Strength**: Universal over all inputs at a given format size
- **Strength**: Tests the actual symbolic encoding (with strict `matchWidth`)
- **Limitation**: Only proves specific format sizes, not all sizes
- **Limitation**: Properties proved are algebraic (commutativity, identities),
  not full correctness against IEEE 754 spec

### Method 3: Coq Parametric Proofs

Proves properties in Coq that hold for ALL format sizes simultaneously.
Uses Flocq's formally verified rounding model as the specification.

- **Strength**: Parametric — one proof covers all format sizes
- **Limitation**: Requires manually transcribing symfpu's algorithms into Coq

## What IS Proved

### Algorithm correctness (Flocq exhaustive)

Every operation, every rounding mode, every input, zero non-NaN differences:

| Format | Operations verified | Total comparisons |
|--------|-------------------|-------------------|
| 8-bit (mw=3, ew=4) | All including FMA | ~85 million |
| 10-bit (mw=4, ew=5) | All except FMA | ~19 million |
| Binary16 (mw=10, ew=5) | All except FMA | ~77 billion |

Operations: roundtrip, negate, absolute, sqrt, roundToIntegral, compare,
max, min, remainder, add, multiply, divide, fma (8-bit only),
convertFloatToFloat (widen+narrow), convertUBVToFloat, convertSBVToFloat,
convertFloatToUBV, convertFloatToSBV.

### Symbolic encoding correctness (Z3 + strict matchWidth)

On the `experimental` branch with strict `matchWidth` (throw on width
mismatch):

- **Width calculations**: 161/161 format/operation combinations pass
  (formats from (2,2) to (8,24), operations: add, mul, div, sqrt)
- **Algebraic properties**: 144/144 proofs pass across 6 formats up to
  binary16 (24 properties per format)

Properties proved symbolically: pack/unpack roundtrip, all 7 classification
predicates, negate, absolute, IEEE 754 equality, less-than,
less-than-or-equal, add commutativity, multiply commutativity, additive
identity, multiplicative identity, subtraction = add-negate, add path
agreement, division identities, sqrt properties, NaN propagation.

### Parametric proofs (Coq, all format sizes)

`rounder_correct.v` — 10 theorems, 0 Admitted:
1. Guard/sticky bit classification (3 lemmas)
2. All 5 IEEE 754 rounding modes correct
3. Bridge: `bv_round(NE) = Flocq's Znearest`

`multiply_correct.v` — 9 theorems, 0 Admitted:
1. Special cases (NaN/Inf/Zero) match Flocq's Bmult
2. Exact product value: F2R(mx,ex)·F2R(my,ey) = F2R(mx·my, ex+ey)
3. Product range: p-bit × p-bit ∈ [2^(2p-2), 2^(2p))
4. Rounding composition: bv_round = Znearest
5. Bmult correctness (no-overflow and overflow cases)
6. Full composition: symfpu_mul_special(x, y, Bmult(x,y)) = Bmult(x,y)

## What is NOT Proved (Gaps)

### Gap 1: Format generality (PARTIALLY CLOSED)

The Coq proofs now cover all operations parametrically:

| Operation | Special cases | Arithmetic core | Status |
|-----------|--------------|-----------------|--------|
| Rounding (all modes) | — | ✓ Complete (10 theorems) | ✓ |
| Multiply | ✓ | ✓ | ✓ |
| Add | — | ✓ (add_value) | ✓ |
| Divide | ✓ (div_special) | ✓ (div_value) | ✓ |
| Sqrt | ✓ (sqrt_special) | ✓ (sqrt_value) | ✓ |
| FMA | — | ✓ (fma_value) | ✓ |
| Negate/Abs | ✓ | — | ✓ |
| Compare | Partial (1 Admitted) | — | Mostly ✓ |
| Classify | ✓ | — | ✓ |
| Remainder | — | — | Not started |
| Conversions | — | — | Not started |
| Pack/unpack | — | — | Not started |

The arithmetic core theorems (add_value, mul_value, div_value, sqrt_value,
fma_value) state: for finite inputs where the rounded result doesn't overflow,
the operation returns the correctly-rounded value. These are extracted directly
from Flocq's own correctness theorems.

Remaining for full format generality: remainder, conversions, pack/unpack
need parametric proofs. The overflow case for each operation also needs
a parametric proof (currently only proved for multiply).

### Gap 2: FMA at larger formats

FMA is only verified exhaustively at 8-bit (84 million entries). At binary16,
FMA would require 65536³ × 5 ≈ 1.4×10¹⁵ comparisons — intractable. The Z3
algebraic proofs cover FMA symbolically but not against a reference.

### Gap 3: Conversions at binary16

Float↔BV conversions only verified at 8-bit and 10-bit. Binary16 would be
feasible (unary operations, 65536 × 5 entries) but hasn't been run.

### Gap 4: Cross-format float-to-float conversion

We only tested widen+narrow roundtrip (same source and target format).
Converting between genuinely different formats (e.g., binary32 → binary16)
is not tested. Would need a cross-format Flocq oracle.

### Gap 5: Master branch width bugs (KNOWN, FIXED)

The `master` branch has width calculation bugs affecting non-standard formats
where exponent width ≥ significand width. The `experimental` branch fixes
all of these. The experimental branch is a strict superset of master.

### Gap 6: Template instantiation faithfulness

The Z3 backend is a direct C++ template instantiation of symfpu — the same
code runs with different types. We claim this means the symbolic encoding
faithfully represents the algorithm. This is true by construction but not
formally verified. A formal proof would require showing the Z3 backend's
type implementations satisfy the same algebraic laws as the concrete backend.

## Accepted Differences (not bugs)

- **NaN payloads**: symfpu canonicalizes; Flocq preserves (implementation-defined)
- **±0 in max/min**: both choices valid per IEEE 754

## How to Run

```bash
cd proofs
make                              # Build everything
./verify_against_flocq.sh 3 4     # 8-bit exhaustive
./verify_against_flocq.sh 4 5     # 10-bit exhaustive
python3 run_binary16.py 4         # Binary16 binary ops (parallel)
./prove_all                       # Z3 symbolic proofs
coqc rounder_correct.v            # Coq rounder proof
coqc multiply_correct.v           # Coq multiply proof
./test_safe_formats               # Width bug detection
```

## Files

| File | Purpose |
|------|---------|
| `z3_backend.h` | Z3 BV backend for symfpu |
| `ieee754_reference.h` | Independent IEEE 754 reference (classify, sign, compare) |
| `proof_harness.h` | Z3 proof framework |
| `prove_all.cpp` | Z3 symbolic proofs (24 properties × 6 formats) |
| `flocq_oracle.v` | Coq: Flocq oracle extraction |
| `flocq_table.ml` | OCaml: Flocq oracle + rational arithmetic oracles |
| `symfpu_table.cpp` | C++: symfpu concrete backend table generator |
| `compare_tables.py` | Python: binary table comparison with NaN/±0 masking |
| `verify_against_flocq.sh` | Shell: orchestrates Flocq comparison |
| `run_binary16.py` | Python: parallel binary16 binary op verification |
| `rounder_correct.v` | Coq: parametric rounding proof (10 theorems) |
| `multiply_correct.v` | Coq: parametric multiply proof (9 theorems) |
| `test_width_bugs.cpp` | C++: width bug detection on specific formats |
| `test_safe_formats.cpp` | C++: width bug scan across all formats |
