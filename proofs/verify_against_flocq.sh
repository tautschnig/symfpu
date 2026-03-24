#!/bin/bash
# verify_against_flocq.sh — Exhaustive comparison of symfpu vs Flocq
set -e

MW=$1; EW=$2; SKIP_FMA=0
[ "$3" = "--skip-fma" ] && SKIP_FMA=1
PACKED=$((1 + EW + MW))
NVALS=$((1 << PACKED))
DIR=$(dirname "$0")

echo "Format: mw=$MW ew=$EW packed=${PACKED}bits ($NVALS values)"
echo "================================================"

PASS=0; FAIL=0

run_cmp() {
  local op=$1; shift
  local label="$op $*"
  local f=$(mktemp) s=$(mktemp)
  "$DIR/flocq_table" $MW $EW $op "$@" > "$f" 2>/dev/null
  "$DIR/symfpu_table" $MW $EW $op "$@" > "$s" 2>/dev/null
  local result
  result=$(python3 "$DIR/compare_tables.py" $MW $EW "$f" "$s" "$op" 2>&1)
  local bad=$(echo "$result" | tail -1 | cut -d' ' -f1)
  local total=$(echo "$result" | tail -1 | cut -d' ' -f2)
  rm -f "$f" "$s"
  if [ "$bad" = "0" ]; then
    echo "  ✓ $label ($total entries)"
    PASS=$((PASS + 1))
  else
    echo "  ✗ $label: $bad mismatches / $total"
    echo "$result" | grep "idx=" | head -3
    FAIL=$((FAIL + 1))
  fi
}

for op in roundtrip neg abs; do run_cmp $op; done
for op in sqrt rti; do for rm in 0 1 2 3 4; do run_cmp $op $rm; done; done
for op in compare max min rem; do run_cmp $op; done

# Conversions with rounding mode
for op in ubv2f sbv2f f2ubv f2sbv f2f_widen; do
  for rm in 0 1 2 3 4; do run_cmp $op $rm; done
done
for op in add mul div; do
  for rm in 0 1 2 3 4; do echo -n "  $op rm=$rm... "; run_cmp $op $rm; done
done
if [ $SKIP_FMA -eq 0 ] && [ $NVALS -le 256 ]; then
  for rm in 0 1 2 3 4; do echo -n "  fma rm=$rm... "; run_cmp fma $rm; done
elif [ $SKIP_FMA -eq 0 ]; then
  echo "  (skipping fma: n=$NVALS too large for n³)"
fi

echo "================================================"
echo "PASS: $PASS  FAIL: $FAIL"
[ $FAIL -eq 0 ] && echo "ALL PASSED" || echo "SOME FAILED"
exit $FAIL
