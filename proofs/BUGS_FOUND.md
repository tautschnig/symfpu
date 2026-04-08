# SymFPU Bug Report: Master Branch

## Overview

This document describes all bugs found in the SymFPU `master` branch during
our verification effort, which formats they affect, and their status on the
`experimental` branch.

The `experimental` branch is a strict superset of `master` — every master
commit has a corresponding experimental commit, plus bug fixes.

## Bug Classification by Format Impact

### Standard IEEE 754 formats

| Format | binary16 (5,11) | binary32 (8,24) | binary64 (11,53) | binary128 (15,113) |
|--------|:-:|:-:|:-:|:-:|
| Bug 1 (syntax) | N/A | N/A | N/A | N/A |
| Bug 3 (widths) | ✓ safe | ✓ safe | ✓ safe | ✓ safe |

**Standard IEEE formats are unaffected by any bug.** All arithmetic operations
produce correct results on both master and experimental branches.

### Non-standard formats (used by SMT-LIB)

SMT-LIB allows arbitrary `(_ FloatingPoint E S)` formats. The width bugs
(Bug 3) affect formats where the unpacked exponent width approaches or
exceeds the significand width. This happens when the exponent is wide
relative to the significand.

| Format | Bug 3 (master) | Bug 3 (experimental) |
|--------|:-:|:-:|
| (2,4) ew=2, sw=4 | ✗ crash | ✓ fixed |
| (3,4) ew=3, sw=4 | ✗ crash | ✓ fixed |
| (3,5) ew=3, sw=5 | ✗ crash | ✓ fixed |
| (4,4) ew=4, sw=4 | ✗ crash | ✓ fixed |
| (4,5) ew=4, sw=5 | ✗ crash | ✓ fixed |
| (5,5) ew=5, sw=5 | ✗ crash | ✓ fixed |
| (5,11) binary16 | ✓ safe | ✓ safe |
| (8,24) binary32 | ✓ safe | ✓ safe |

The general rule: a format (E, S) is safe on master if
`UnpackedFloat::significandWidth(fmt) >= UnpackedFloat::exponentWidth(fmt)`
after the exponent width expansion for subnormal normalization.

---

## Bug 1: `isCatastrophicCancellation` syntax error

**Severity**: Compilation failure (dead code)
**Branches**: Both master and experimental
**Formats affected**: None (function is never called by any operation)
**Found by**: Static analysis during proof review

**Description**: `core/add.h` lines 756-757:
```cpp
ubv leftExtract(left.getSignificand.extract(topBit, bottomBit));   // MISSING ()
ubv rightExtract(right.getSignificand.extract(topBit, bottomBit)); // MISSING ()
```

**Fix**: Add `()` after `getSignificand`. We committed this fix on our
`master` branch (commit `b6a823e`).

**Impact**: Zero. The function `isCatastrophicCancellation` is a utility
for callers to detect catastrophic cancellation in subtraction. It is not
called by any SymFPU operation (add, multiply, divide, sqrt, fma, etc.).
No SMT solver using SymFPU would instantiate this function unless they
explicitly call it, in which case they would get a compilation error.

---

## Bug 2: `convertFloatToBVRTZ` out-of-range behavior (by design)

**Severity**: Documentation/API issue, not a correctness bug
**Branches**: Both (by design)
**Formats affected**: All formats, but only for out-of-range inputs

**Description**: `convertFloatToBVRTZ` is a fast-path optimization for
float-to-unsigned-BV conversion in round-toward-zero mode. It does NOT
check for overflow. Its documentation states:

> "Only handles normal, subnormal and zero cases, overflow of targetWidth
> will give junk. Inf, NaN, and overflow must be handled by the caller."

For inputs where the float value exceeds `2^targetWidth - 1`, the function
returns incorrect results. The general `convertFloatToUBV` function handles
overflow correctly.

**Our finding**: We initially reported this as a bug when our Z3 proof
`f2bv_rtz_agree` found a disagreement on format (5,5). After reading the
documentation, we reclassified it as by-design behavior and added
`PRECONDITION(!input.getNaN())` and `PRECONDITION(!input.getInf())` to
make the constraints explicit in code.

**Impact**: Any solver using `convertFloatToBVRTZ` must check overflow
before calling it. If they don't, they get wrong results for large values.

---

## Bug 3: Width calculation bugs (master only)

**Severity**: Crashes (symbolic backends) or silent wrong results (concrete)
**Branches**: Master only — fixed on experimental
**Formats affected**: Non-standard formats where exponent width ≥ significand width

**Description**: Multiple locations in `core/` assume that the significand
is at least as wide as the exponent. When this assumption is violated:

- **Symbolic backends** (CVC5, Bitwuzla): `matchWidth` assertion failure
  or Z3 sort mismatch → crash
- **Concrete backend** (`simpleExecutable`): Silent truncation of high bits
  in the exponent → potentially wrong results (though often correct because
  the truncated bits are unused)

**Affected code locations**:

| File | Line | Issue | Fix commit |
|------|------|-------|-----------|
| `core/rounder.h` | 401 | `subnormalShiftPrepared.matchWidth(extractedSignificand)` | `4e5aa4d` |
| `core/rounder.h` | 577 | Same in `originalRounder` | `4e5aa4d` |
| `core/add.h` | 350-351 | `shiftAmount.resize(negatedSmaller.getWidth())` | `4dadf6c` |
| `core/convert.h` | various | Width issues in conversions | `aeaa3fa` |
| `core/sqrt.h` | various | Subnormal square root issues | `37fe5b0` |
| `core/packing.h` | various | Pack/unpack width issues | `4e5aa4d` |

**Reproduction**: Run `test_safe_formats` (in `proofs/`) on master:
```
Master:       58/161 format/operation combinations pass
Experimental: 161/161 pass
```

**Detailed format analysis**:

We tested all formats with 2 ≤ ew ≤ 8 and 2 ≤ sw ≤ 24. On master,
the following operations crash for the listed formats:

- **All operations** crash for: (2,2), (2,3), (3,2), (3,3), (4,2), (4,3),
  (5,2), (5,3), (5,4), (6,2)-(6,5), (7,2)-(7,6), (8,2)-(8,7)
- **Division** additionally crashes for: (3,4), (3,5), (4,4), (4,5), (5,5)
- **Addition** additionally crashes for: (4,4), (4,5), (5,5)

On experimental, ALL 161 combinations pass.

**Impact on SMT solvers**: CVC5 and Bitwuzla use SymFPU for floating-point
reasoning. The SMT-LIB standard allows arbitrary `(_ FloatingPoint E S)`
formats. A query using a non-standard format like `(_ FloatingPoint 5 5)`
would crash or produce wrong results on solvers using the master branch.

This was reported as [bitwuzla#130](https://github.com/bitwuzla/bitwuzla/issues/130)
and [cvc5#12306](https://github.com/cvc5/cvc5/issues/12306).

---

## Summary

| Bug | Severity | Standard formats | Non-standard formats | Fixed on experimental |
|-----|----------|:---:|:---:|:---:|
| 1: Syntax error | Dead code | ✓ safe | ✓ safe | No (same bug) |
| 2: RTZ overflow | By design | ✓ safe | ✓ safe | N/A |
| 3: Width bugs | Crash/wrong | ✓ safe | ✗ crash/wrong | ✓ fixed |

**Recommendation**: Use the `experimental` branch. It fixes all width bugs
and is a strict superset of master (no functionality lost).
