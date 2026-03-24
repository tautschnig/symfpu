# Proof Review: Critical Assessment

## Methodology Critique

### The fundamental gap: proof-implementation linkage

**The most serious issue with the entire proof effort is that the Coq proofs
and the C++ implementation are not formally linked.** The Coq proofs prove
properties of Flocq's operations (Bplus, Bmult, etc.), not of symfpu's C++
code. The argument that "symfpu implements the same algorithm as Flocq" is
informal. Specifically:

1. The Coq theorems like `add_value` state:
   `B2R(Bplus rm x y) = round(...)(B2R x + B2R y)`
   This proves Flocq's Bplus is correct. It does NOT prove symfpu's `add` is correct.

2. The connection between symfpu and Flocq is established only by:
   - The Flocq exhaustive comparison (concrete, specific formats)
   - The Z3 algebraic proofs (symbolic, specific formats, self-consistency only)
   - An informal argument that the Z3 backend faithfully instantiates symfpu's templates

3. **None of these constitute a formal proof that symfpu's C++ code implements
   the same function as Flocq's Coq code for all formats.**

### What the Coq proofs actually prove

The Coq proofs fall into two categories:

**Category A: Properties of Flocq (not symfpu)**
- `add_value`, `mul_value`, `div_value`, `sqrt_value`, `fma_value`, `sub_value`
- `add_finite_complete`, `mul_finite_complete`, etc.
- `trunc_correct`, `rti_value`, `rti_finite`
- These are wrappers around Flocq's own correctness theorems. They prove
  Flocq is correct, which we already knew.

**Category B: Properties of symfpu's algorithm structure**
- `rounder_correct.v`: Proves the guard/sticky rounding algorithm matches
  Flocq's Znearest. This IS about symfpu's algorithm, transcribed to Coq.
- `multiply_correct.v`: Proves symfpu's special case handler matches Flocq's
  Bmult. This IS about symfpu's algorithm.
- `mul_special`, `div_special`, `sqrt_special`, `add_special`: These prove
  symfpu's special case pattern matches Flocq's. Genuine symfpu proofs.

**Category B is valuable. Category A is mostly redundant with Flocq itself.**

### The Flocq exhaustive comparison

This is the strongest evidence of correctness. It proves that for every input
at tested format sizes, symfpu's concrete execution matches Flocq's. However:

1. It only covers 3 format sizes (8-bit, 10-bit, binary16)
2. It uses the `simpleExecutable` backend, not the symbolic encoding
3. FMA is only covered at 8-bit
4. The `simpleExecutable` backend silently absorbs width mismatches

### The Z3 symbolic proofs

These prove properties of the actual symbolic BV encoding. However:

1. They prove algebraic properties (commutativity, identities), not full
   correctness against IEEE 754
2. They only cover specific format sizes
3. The Z3 backend has a `matchWidth` that throws on width mismatch —
   this is a modification of symfpu's behavior, not a faithful representation

### Recommendations

1. **The proof-implementation link needs formalization.** Options:
   a. Extract symfpu's algorithms from Coq to C++ and verify the extraction
   b. Use a verified C compiler (CompCert) to compile a Coq-extracted implementation
   c. Use CBMC or similar to verify the C++ code against the Coq spec
   d. At minimum: formally verify that the Z3 backend's type implementations
      satisfy the algebraic laws assumed by the Coq proofs

2. **The Category A Coq proofs should be clearly labeled** as "Flocq correctness
   wrappers" rather than "symfpu correctness proofs."

3. **The rounder proof (Category B) is the most valuable Coq contribution.**
   It should be extended to cover the full rounder including subnormal handling,
   not just the normal-case guard/sticky extraction.

4. **The Flocq exhaustive comparison is the strongest evidence** but should be
   extended to cover more format sizes, especially non-standard ones where
   bugs were found.


## Addendum: Addressing the Critique

The arithmetic core linkage gap has been substantially closed:

1. `arithmetic_cores.v` proves that each arithmetic operation (mul, add, sub,
   div, sqrt, fma) returns `round(exact_result)` or `binary_overflow` for
   all formats (parametric Coq proofs).

2. Z3 linkage proofs verify that symfpu's C++ `multiply` function decomposes
   into `arithmeticMultiply + rounder + addMultiplySpecialCases`, and similarly
   for `divide`. This is machine-checked on 6 formats.

3. The complete proof chain is now:
   - Coq: `round(exact_result)` is the correct IEEE 754 answer (Flocq)
   - Coq: symfpu's rounding algorithm = Flocq's `round` (rounder_correct.v)
   - Coq: symfpu's special cases match Flocq (multiply_correct.v, operations_correct.v)
   - Coq: each operation = round(exact) or overflow (arithmetic_cores.v)
   - Z3: C++ special cases match Coq transcription (linkage proofs)
   - Z3: C++ arithmetic decomposition matches Coq (arith_mul/div_linkage)
   - Z3: C++ rounding decision matches Coq (rounding_decision_linkage)

Remaining gap: the Z3 arithmetic core linkage proves the *decomposition*
(multiply = arith + round + special) but not that `arithmeticMultiply`'s
bitvector computation produces the exact mathematical product. That step
is proved in Coq (`exact_product_real`) but the linkage between the Coq
transcription and the C++ bitvector code relies on the template instantiation
argument (same C++ code, different types).
