#!/bin/bash
# run_kani_proofs.sh — Reproducible Kani verification of SymFPU-RS
# Each proof exhaustively checks ALL inputs for 8-bit format (256 values).
set -e

cd "$(dirname "$0")"
source "$HOME/.cargo/env"

TIMEOUT=600  # 10 minutes per proof

echo "SymFPU-RS Kani Verification"
echo "==========================="
echo "Format: 8-bit (ew=4, sw=4, 256 values)"
echo "Timeout: ${TIMEOUT}s per proof"
echo ""

PASS=0; FAIL=0; ERR=0

run_proof() {
    local name=$1
    local unwind=$2
    echo -n "  $name (unwind=$unwind)... "
    
    local result
    result=$(timeout ${TIMEOUT} cargo kani \
        --harness "kani_proofs::$name" \
        --unwind "$unwind" \
        2>&1) || true
    
    if echo "$result" | grep -q "VERIFICATION:- SUCCESSFUL"; then
        local time=$(echo "$result" | grep "Verification Time:" | awk '{print $3}')
        echo "✓ VERIFIED ($time)"
        PASS=$((PASS + 1))
    elif echo "$result" | grep -q "VERIFICATION:- FAILED"; then
        echo "✗ FAILED"
        echo "$result" | grep "Failed Checks:" | head -3
        FAIL=$((FAIL + 1))
    else
        echo "? TIMEOUT/ERROR"
        ERR=$((ERR + 1))
    fi
}

echo "--- Structural properties ---"
run_proof pack_unpack_roundtrip 10
run_proof negate_involutive 10

echo ""
echo "--- Algebraic properties (all 256×256 input pairs) ---"
run_proof multiply_commutative 300
run_proof add_commutative 300
run_proof div_self_is_one 300

echo ""
echo "--- Safety properties ---"
run_proof sqrt_non_negative 300
run_proof nan_propagation 300

echo ""
echo "==========================="
echo "PASS: $PASS  FAIL: $FAIL  ERROR: $ERR"
echo "Total: $((PASS + FAIL + ERR))"
[ $FAIL -eq 0 ] && [ $ERR -eq 0 ] && echo "ALL VERIFIED" || echo "SOME FAILED"

echo ""
echo "--- IEEE 754 correctness vs Flocq (all rounding modes) ---"
for h in mul_rne mul_rna mul_rtp mul_rtn mul_rtz \
         add_rne add_rna add_rtp add_rtn add_rtz \
         div_rne div_rna div_rtp div_rtn div_rtz \
         sqrt_rne sqrt_rna sqrt_rtp sqrt_rtn sqrt_rtz \
         rem_correct; do
    run_proof $h 300
done
