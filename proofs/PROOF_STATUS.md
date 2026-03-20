# SymFPU Proof Status

## Approach

We verify symfpu's IEEE 754 implementations using Z3's QF_BV (quantifier-free
bit-vector) logic. This is NOT circular — we do NOT use Z3's floating-point
theory (which itself uses symfpu via CVC5). Instead:

1. A **Z3 BV backend** (`z3_backend.h`) instantiates symfpu's C++ templates to
   produce Z3 bit-vector expressions directly.
2. An **independent IEEE 754 reference** (`ieee754_reference.h`) implements
   classification, sign ops, comparisons, and packing from scratch in pure BV.
3. We prove equivalence between symfpu's encoding and the reference, plus
   algebraic properties of arithmetic operations.

Each proof is **universal over ALL inputs** of the given format size. Z3 returns
UNSAT iff the property holds for every possible input — this is a genuine proof,
not testing.

## Format Sizes Verified

| Format | Packed bits | Exponent | Significand | Status |
|--------|------------|----------|-------------|--------|
| (2,4)  | 6          | 2        | 4           | Partial (backend width issue on mul/sqrt) |
| (3,4)  | 7          | 3        | 4           | ✓ All pass |
| (3,5)  | 8          | 3        | 5           | ✓ All pass |
| (4,4)  | 8          | 4        | 4           | ✓ All pass |
| (5,5)  | 10         | 5        | 5           | ✓ All pass |
| (5,11) | 16         | 5        | 11          | ✓ All pass (IEEE binary16) |

## Properties Proved

### Structural (vs independent reference)

| Property | Description | Status |
|----------|-------------|--------|
| `pack_unpack_roundtrip` | `pack(unpack(x)) == x` for all non-NaN x | ✓ Proved |
| `isNaN` | Matches independent NaN classification | ✓ Proved |
| `isInfinite` | Matches independent infinity classification | ✓ Proved |
| `isZero` | Matches independent zero classification | ✓ Proved |
| `isNormal` | Matches independent normal classification | ✓ Proved |
| `isSubnormal` | Matches independent subnormal classification | ✓ Proved |
| `isPositive` | Matches independent positive classification | ✓ Proved |
| `isNegative` | Matches independent negative classification | ✓ Proved |
| `negate` | Matches independent sign-flip | ✓ Proved |
| `absolute` | Matches independent abs | ✓ Proved |
| `ieee754Equal` | Matches independent IEEE equality (+0==-0, NaN≠NaN) | ✓ Proved |
| `lessThan` | Matches independent IEEE less-than | ✓ Proved |
| `lessThanOrEqual` | Matches independent IEEE less-than-or-equal | ✓ Proved |

### Algebraic Properties of Arithmetic

| Property | Description | Status |
|----------|-------------|--------|
| `add_commutative` | `add(a,b) == add(b,a)` for all a,b,rm | ✓ Proved |
| `mul_commutative` | `mul(a,b) == mul(b,a)` for all a,b,rm | ✓ Proved |
| `add_zero_identity_RNE` | `add(a,+0) == a` for non-NaN, non-(-0) a | ✓ Proved |
| `mul_one_identity` | `mul(a,1) == a` for finite non-zero a | ✓ Proved |
| `sub_is_add_neg` | `sub(a,b) == add(a,-b)` for all a,b,rm | ✓ Proved |
| `add_paths_agree` | `add` and `dualPathAdd` produce same results | ✓ Proved |
| `div_one_identity` | `div(a,1) == a` for finite non-zero a | ✓ Proved |
| `div_self` | `div(a,a) == 1` for finite non-zero a | ✓ Proved |
| `sqrt_one` | `sqrt(1) == 1` for all rounding modes | ✓ Proved |
| `sqrt_non_negative` | `sqrt(positive) >= 0` (never NaN or negative) | ✓ Proved |
| `nan_propagation` | `add(NaN,x)` and `mul(NaN,x)` are NaN | ✓ Proved |

### Internal Consistency

| Property | Description | Status |
|----------|-------------|--------|
| `add_paths_agree` | Two add implementations agree | ✓ Proved |

## Not Yet Proved

- Full correctness of arithmetic against independent "infinite precision then round"
  reference (WIP: `mul_vs_reference` has counterexamples due to bugs in the
  reference implementation, not in symfpu — the reference's overflow/underflow
  and subnormal handling needs fixing)
- `fma` correctness (the correct version; `fmaBroken` is known buggy)
- `remainder` correctness
- `roundToIntegral` correctness
- `convertFloatToFloat` correctness
- `convertUBVToFloat` / `convertSBVToFloat` / `convertFloatToUBV` / `convertFloatToSBV`
- `max` / `min` correctness
- `smtlibEqual` (structural equality)
- Properties for formats larger than binary16 (e.g., binary32, binary64)

## Known Issues

- Format (2,4) has Z3 backend width mismatches for multiply/sqrt/fma due to
  the exponent width being very close to the significand width. This is a
  backend limitation, not a symfpu bug. All other formats work.

## How to Run

```bash
cd proofs
make
./prove_all
```

## Files

- `z3_backend.h` — Z3 BV backend for symfpu (traits class)
- `ieee754_reference.h` — Independent IEEE 754 reference in pure Z3 BV
- `proof_harness.h` — Proof framework (solver setup, result reporting)
- `prove_all.cpp` — Main driver with all proof obligations
- `smoke_test.cpp` — Quick compilation/sanity test
