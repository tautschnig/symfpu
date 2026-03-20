#!/bin/bash
# verify_against_flocq.sh — Exhaustive comparison of symfpu vs Flocq
# Usage: ./verify_against_flocq.sh <mw> <ew>
set -e

MW=$1
EW=$2
PACKED=$((1 + EW + MW))
NVALS=$((1 << PACKED))
DIR=$(dirname "$0")

echo "Format: mw=$MW ew=$EW packed=${PACKED}bits ($NVALS values)"
echo "================================================"

PASS=0
FAIL=0

compare() {
    local op=$1 rm=$2
    local label="$op"
    [ "$rm" != "" ] && label="$op rm=$rm"

    local f_file=$(mktemp)
    local s_file=$(mktemp)

    if [ "$rm" != "" ]; then
        $DIR/flocq_table $MW $EW $op $rm > "$f_file" 2>/dev/null
        $DIR/symfpu_table $MW $EW $op $rm > "$s_file" 2>/dev/null
    else
        $DIR/flocq_table $MW $EW $op > "$f_file" 2>/dev/null
        $DIR/symfpu_table $MW $EW $op > "$s_file" 2>/dev/null
    fi

    # Compare masking NaN payload differences
    local result
    result=$(python3 -c "
import struct, sys
mw, ew = $MW, $EW
max_exp = (1 << ew) - 1
def is_nan(v):
    return ((v >> mw) & max_exp) == max_exp and (v & ((1 << mw) - 1)) != 0

with open('$f_file', 'rb') as f: fd = f.read()
with open('$s_file', 'rb') as f: sd = f.read()
assert len(fd) == len(sd), f'size mismatch {len(fd)} vs {len(sd)}'
n = len(fd) // 2
bad = 0
for i in range(n):
    fv = struct.unpack_from('<H', fd, i*2)[0]
    sv = struct.unpack_from('<H', sd, i*2)[0]
    if fv != sv and not (is_nan(fv) and is_nan(sv)):
        bad += 1
        if bad <= 3:
            print(f'  idx={i}: flocq={fv} symfpu={sv}', file=sys.stderr)
if bad:
    print(f'FAIL:{bad}/{n}')
else:
    print(f'PASS:{n}')
" 2>&1)

    rm -f "$f_file" "$s_file"

    if echo "$result" | grep -q "^PASS:"; then
        local count=$(echo "$result" | grep "^PASS:" | cut -d: -f2)
        echo "  ✓ $label ($count entries)"
        PASS=$((PASS + 1))
    else
        echo "  ✗ $label: $result"
        FAIL=$((FAIL + 1))
    fi
}

# Unary ops
for op in roundtrip neg abs; do
    compare $op
done

# Sqrt
for rm in 0 1 2 3 4; do
    compare sqrt $rm
done

# Binary ops
for op in add mul div; do
    for rm in 0 1 2 3 4; do
        echo -n "  $op rm=$rm... "
        compare $op $rm
    done
done

echo "================================================"
echo "PASS: $PASS  FAIL: $FAIL"
[ $FAIL -eq 0 ] && echo "ALL PASSED" || echo "SOME FAILED"
exit $FAIL
