# Proof-Implementation Linkage

## The Problem

The Coq proofs prove properties of Flocq's operations and of abstract
algorithms transcribed into Coq. The C++ implementation is separate.
How do we know the C++ code implements the same algorithm?

## Current Linkage Mechanisms

### 1. Template instantiation (structural)

The Z3 backend (`z3_backend.h`) is a C++ class that implements the same
`traits` interface as `simpleExecutable`. When symfpu's template code is
instantiated with the Z3 backend, it produces Z3 BV expressions that
represent the exact computation the C++ code performs. This is not a
separate implementation — it IS the same code, just with different types.

**Strength**: The Z3 expressions are derived from the same source code.
**Weakness**: The Z3 backend's type implementations must faithfully model
BV semantics. A bug in `z3_backend.h` (e.g., wrong sign extension) would
produce wrong expressions without detection.

### 2. Flocq exhaustive comparison (semantic)

The `simpleExecutable` backend executes the same template code with
concrete 64-bit integers. Comparing its output against Flocq proves the
algorithm is correct for tested inputs.

**Strength**: Tests the actual C++ code path.
**Weakness**: Only specific format sizes. Concrete backend absorbs width issues.

### 3. Coq algorithm transcription (structural)

The Coq proofs in `rounder_correct.v` and `multiply_correct.v` transcribe
symfpu's algorithms (guard/sticky extraction, rounding decision, special
case handling) into Coq and prove them correct.

**Strength**: Proves the algorithm structure, not just input/output behavior.
**Weakness**: The transcription is manual — could diverge from the C++ code.

## How to Verify the Link Automatically

### Approach A: CI-enforced consistency checks

For each Coq-transcribed algorithm, add a Z3 proof that the Coq version
(re-implemented in the Z3 backend) agrees with symfpu's template instantiation.

Example for the rounding decision:
```cpp
// In prove_all.cpp:
// Coq's round_decision transcribed to C++:
auto coq_round_up = [](mode rm, bool sign, bool even, bool guard, bool sticky) {
    switch(rm) {
        case RNE: return guard && (sticky || !even);
        case RNA: return guard;
        case RTP: return !sign && (guard || sticky);
        case RTN: return sign && (guard || sticky);
        case RTZ: return false;
    }
};
// Prove: for all inputs, coq_round_up == symfpu's roundingDecision
```

This creates a machine-checkable link between the Coq transcription and
the C++ code.

### Approach B: Source-level verification

Use a C/C++ verification tool (CBMC, Frama-C, or VeriFast) to verify
the C++ code against formal specifications derived from the Coq proofs.
This would provide the strongest link but requires significant tooling.

### Approach C: Extraction-based verification

Extract the Coq algorithms to C or OCaml, compile them, and compare
their output against symfpu's output for all inputs at tested format sizes.
This is similar to the Flocq comparison but uses our own Coq algorithms
as the reference instead of Flocq's.

## What We Implement in CI

We implement Approach A: for each algorithm transcribed in Coq, add a
Z3 proof that the transcription matches the template instantiation.

The CI checks:
1. Coq proofs compile with 0 Admitted
2. Z3 proofs pass on the experimental branch
3. Flocq exhaustive comparison passes for 8-bit and 10-bit
4. No new `Admitted` in Coq files
5. Known bugs are still flagged (regression detection)
