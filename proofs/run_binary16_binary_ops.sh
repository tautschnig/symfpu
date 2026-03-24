#!/bin/bash
# run_binary16_binary_ops.sh — Run all binary16 binary op verifications in parallel
set -e
DIR=$(dirname "$0")
MW=10; EW=5
LOGDIR="$DIR/binary16_results"
mkdir -p "$LOGDIR"

run_one() {
  local op=$1 rm=$2
  local label="${op}_rm${rm}"
  local f=$(mktemp) s=$(mktemp)
  echo "[$(date +%H:%M:%S)] START $label"
  "$DIR/flocq_table" $MW $EW $op $rm > "$f" 2>/dev/null
  "$DIR/symfpu_table" $MW $EW $op $rm > "$s" 2>/dev/null
  local result=$(python3 "$DIR/compare_tables.py" $MW $EW "$f" "$s" 2>&1)
  local bad=$(echo "$result" | tail -1 | cut -d' ' -f1)
  local total=$(echo "$result" | tail -1 | cut -d' ' -f2)
  rm -f "$f" "$s"
  if [ "$bad" = "0" ]; then
    echo "[$(date +%H:%M:%S)] PASS $label ($total entries)" | tee "$LOGDIR/$label.result"
  else
    echo "[$(date +%H:%M:%S)] FAIL $label: $bad mismatches / $total" | tee "$LOGDIR/$label.result"
  fi
}

# Launch all 14 jobs in parallel
for op in add mul div; do
  for rm in 0 1 2 3 4; do
    # Skip add rm=0 — already done
    [ "$op" = "add" ] && [ "$rm" = "0" ] && continue
    run_one $op $rm &
  done
done

echo "[$(date +%H:%M:%S)] All 14 jobs launched. Waiting..."
wait
echo "[$(date +%H:%M:%S)] All done."
echo
echo "=== RESULTS ==="
cat "$LOGDIR"/*.result | sort
echo
PASS=$(grep -c PASS "$LOGDIR"/*.result 2>/dev/null || echo 0)
FAIL=$(grep -c FAIL "$LOGDIR"/*.result 2>/dev/null || echo 0)
echo "PASS: $PASS  FAIL: $FAIL"
