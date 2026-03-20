# AGENTS.md — SymFPU Codebase Guide

## Overview

SymFPU is a C++ template library implementing IEEE 754 / SMT-LIB floating-point
operations in terms of bit-vector operations. Authored by Martin Brain, GPL v3.

## Architecture

Templated on a `traits` class providing base types (bit-vectors, propositions,
rounding modes, FP format info). Same algorithmic code can be:
- Executed concretely (`simpleExecutable` backend)
- Used to build symbolic BV expressions (`cvc4_symbolic`, `cprover_exprt`, or our `z3_backend`)

### Directory Structure

- `core/` — Algorithmic heart: all FP operations as template functions
- `baseTypes/` — Backend implementations (concrete and symbolic)
- `applications/` — Test harness and reference implementations
- `utils/` — Shared utilities
- `proofs/` — Formal verification infrastructure (Z3 QF_BV proofs)

### Core Algorithms (in `core/`)

| File | Key Functions |
|------|--------------|
| `add.h` | `add`, `dualPathAdd`, `addWithBypass`, `arithmeticAdd` |
| `multiply.h` | `multiply`, `arithmeticMultiply` |
| `divide.h` | `divide`, `arithmeticDivide` |
| `sqrt.h` | `sqrt`, `arithmeticSqrt` |
| `fma.h` | `fma`, `fmaBroken` (intentionally buggy) |
| `remainder.h` | `remainder`, `arithmeticRemainder` |
| `rounder.h` | `rounder`, `customRounder`, `originalRounder` |
| `convert.h` | `convertFloatToFloat`, `roundToIntegral`, `convertUBVToFloat`, etc. |
| `compare.h` | `smtlibEqual`, `ieee754Equal`, `lessThan`, `lessThanOrEqual`, `max`, `min` |
| `classify.h` | `isNormal`, `isSubnormal`, `isZero`, `isInfinite`, `isNaN`, `isPositive`, `isNegative` |
| `sign.h` | `negate`, `absolute` |
| `packing.h` | `pack`, `unpack` |
| `operations.h` | BV helpers: expanding arithmetic, conditional ops, shifts, dividers, sqrt |

### Data Representation (`unpackedFloat`)

- `nan`, `inf`, `zero` — boolean flags
- `sign` — boolean
- `exponent` — signed BV (unbiased)
- `significand` — unsigned BV (explicit leading 1 for normals)
- Subnormals are normalised in unpacked form

### Operation Pattern

Each arithmetic op follows: `arithmetic<Op>()` → `rounder()` → `add<Op>SpecialCases()`

### Known Bugs

`fmaBroken` in `fma.h` is explicitly documented as buggy (3 known issues).

### Build

```
ln -sf /path/to/symfpu.git /path/to/symfpu   # symlink for includes
make
```

### Verification

See `proofs/PROOF_STATUS.md` for the formal verification status.
Run proofs: `cd proofs && make && ./prove_all`
