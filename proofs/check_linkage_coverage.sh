#!/bin/bash
# check_linkage_coverage.sh — Verify every Coq-transcribed algorithm has a Z3 linkage proof
set -e

PROVE_ALL="proofs/prove_all.cpp"
COQ_FILES="proofs/rounder_correct.v proofs/multiply_correct.v proofs/operations_correct.v"

echo "Checking proof-implementation linkage coverage..."

# Algorithms transcribed from symfpu C++ into Coq (Category B)
# Each needs a corresponding _linkage proof in prove_all.cpp
ALGORITHMS=(
  "rounding_decision"    # round_up in rounder_correct.v ↔ roundingDecision in rounder.h
  "mul_special"          # symfpu_mul_special in multiply_correct.v ↔ addMultiplySpecialCases
  "div_special"          # div_special in operations_correct.v ↔ addDivideSpecialCases
  "sqrt_special"         # sqrt_special in operations_correct.v ↔ addSqrtSpecialCases
  "arith_mul"            # multiply_core in arithmetic_cores.v ↔ arithmeticMultiply+rounder
  "arith_div"            # div_core in arithmetic_cores.v ↔ arithmeticDivide+rounder
)

PASS=0
FAIL=0

for alg in "${ALGORITHMS[@]}"; do
  linkage="${alg}_linkage"
  if grep -q "$linkage" "$PROVE_ALL"; then
    echo "  ✓ $alg → $linkage"
    PASS=$((PASS + 1))
  else
    echo "  ✗ $alg — MISSING linkage proof"
    FAIL=$((FAIL + 1))
  fi
done

# Also check that Category A theorems (Flocq wrappers) are labeled
echo ""
echo "Category A (Flocq wrappers — no linkage needed):"
FLOCQ_WRAPPERS=(
  "add_value" "mul_value" "div_value" "sqrt_value" "fma_value" "sub_value"
  "add_overflow" "div_overflow" "fma_overflow"
  "add_finite_complete" "mul_finite_complete" "div_finite_complete" "fma_finite_complete"
  "trunc_correct" "rti_value" "rti_finite"
  "widen_exact" "narrowing_correct" "round_in_format"
  "value_in_format" "small_int_exact" "remainder_exact"
)
for thm in "${FLOCQ_WRAPPERS[@]}"; do
  if grep -q "Theorem $thm\|Lemma $thm" $COQ_FILES; then
    echo "  · $thm (Flocq wrapper)"
  fi
done

echo ""
echo "Category B (symfpu algorithm transcriptions — linkage required):"
for alg in "${ALGORITHMS[@]}"; do
  echo "  · $alg"
done

echo ""
echo "Linkage coverage: $PASS/$((PASS + FAIL))"
[ $FAIL -eq 0 ] && echo "ALL LINKED" || echo "MISSING LINKAGE"
exit $FAIL
