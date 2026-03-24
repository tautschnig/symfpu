# Bugs Found in SymFPU

## Bug 1: `isCatastrophicCancellation` syntax error

**File**: `core/add.h`, lines 756-757 (master), same on experimental
**Severity**: Compilation failure — function is dead code
**Branches affected**: Both master and experimental

**Description**: Missing parentheses on `getSignificand`:
```cpp
ubv leftExtract(left.getSignificand.extract(topBit, bottomBit));   // BUG
ubv rightExtract(right.getSignificand.extract(topBit, bottomBit)); // BUG
```
Should be:
```cpp
ubv leftExtract(left.getSignificand().extract(topBit, bottomBit));
ubv rightExtract(right.getSignificand().extract(topBit, bottomBit));
```

**Reproduction**: Any attempt to instantiate `isCatastrophicCancellation` fails:
```
error: invalid use of member function 'getSignificand' (did you forget the '()' ?)
```

**Impact**: The function cannot be used by any caller. It's not called by any
symfpu operation, so core correctness is unaffected.

---

## Bug 2: `convertFloatToBVRTZ` returns junk for out-of-range inputs (by design)

**File**: `core/convert.h`
**Severity**: Wrong results for specific formats
**Branches affected**: Experimental (not tested on master due to width bugs)

**Description**: The RTZ-specific fast path for float-to-unsigned-BV conversion
produces different results from the general `convertFloatToUBV` with RTZ mode.

**Reproduction**: Z3 proof `f2bv_rtz_agree` on format (5,5) = 10-bit float:
```
Format: float10(5,5)
Input: a = 0b0110010110 = 406 (packed)
Decoding: sign=0, exp=01100=12, sig=1011=11
  biased_exp=12, unbiased=12-15=-3, val = 1.1011 * 2^(-3) = 0.2109375
convertFloatToUBV(RTZ, a, 10) ≠ convertFloatToBVRTZ(a, 10)
```

The proof passes on 5 of 6 tested formats: (2,4), (3,4), (3,5), (4,4), (5,11).
Fails only on (5,5) where exponent width equals significand width.

**Impact**: Callers must check overflow before calling `convertFloatToBVRTZ`.
The function's documentation states: "overflow of targetWidth will give junk.
Inf, NaN, and overflow must be handled by the caller." This is by design,
not a bug. Our Z3 proof `f2bv_rtz_agree` now correctly constrains inputs
to be in range.

---

## Bug 3: Master branch width calculation bugs

**File**: Multiple files in `core/`
**Severity**: Crashes (symbolic backends) or silent wrong results (concrete)
**Branches affected**: Master only — fixed on experimental

**Description**: `matchWidth` assumes significand width ≥ exponent width.
Violated for non-standard formats where exponent is wide relative to significand.

**Reproduction**: `test_safe_formats` on master: 103/161 format/op combinations
crash. On experimental: 0/161 crash.

**Key fix commits on experimental**:
- `4e5aa4d` Fix crashes in formats with exponents longer than significands
- `4dadf6c` Change how the shift amount is handled in addition
- `37fe5b0` Handle the issues with subnormal square roots
- `aeaa3fa` Fix a bug in float-to-float conversion

**Impact**: Standard IEEE formats (binary16/32/64/128) are unaffected.
Non-standard formats used by SMT solvers (e.g., (_ FloatingPoint 10 47))
crash or produce wrong results.
