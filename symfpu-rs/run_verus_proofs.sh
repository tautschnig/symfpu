#!/bin/bash
# run_verus_proofs.sh — Reproducible Verus verification of SymFPU-RS
# Proves rounding properties parametrically (all bit-widths, all inputs).
set -e

VERUS_DIR="${VERUS_DIR:-/tmp/verus/source}"
PROOF_DIR="$(dirname "$0")/verus_proofs"
TIMEOUT=120  # 2 minutes per file

echo "SymFPU-RS Verus Verification"
echo "============================"
echo "Verus: $VERUS_DIR"
echo "Timeout: ${TIMEOUT}s per file"
echo ""

source "$HOME/.cargo/env"
cd "$VERUS_DIR" && source ../tools/activate 2>/dev/null

PASS=0; FAIL=0

for proof_file in "$PROOF_DIR"/*.rs; do
    name=$(basename "$proof_file" .rs)
    echo -n "  $name... "
    
    result=$(timeout ${TIMEOUT} "$VERUS_DIR/target-verus/release/verus" "$proof_file" 2>&1) || true
    
    verified=$(echo "$result" | grep "verified" | grep -oP '\d+ verified' | head -1)
    errors=$(echo "$result" | grep "errors" | grep -oP '\d+ errors' | head -1)
    
    if echo "$result" | grep -q "0 errors"; then
        echo "✓ $verified"
        PASS=$((PASS + 1))
    else
        echo "✗ $errors"
        echo "$result" | grep "error" | head -3
        FAIL=$((FAIL + 1))
    fi
done

echo ""
echo "============================"
echo "PASS: $PASS  FAIL: $FAIL"
[ $FAIL -eq 0 ] && echo "ALL VERIFIED" || echo "SOME FAILED"
