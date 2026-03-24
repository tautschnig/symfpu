#!/usr/bin/env python3
"""compare_tables.py — Compare two binary tables, masking NaN payload differences.
±0 sign differences are ONLY masked for max/min (where IEEE 754 allows either)."""
import struct, sys

mw = int(sys.argv[1])
ew = int(sys.argv[2])
f1 = sys.argv[3]
f2 = sys.argv[4]
op = sys.argv[5] if len(sys.argv) > 5 else ""

max_exp = (1 << ew) - 1

def is_nan(v):
    return ((v >> mw) & max_exp) == max_exp and (v & ((1 << mw) - 1)) != 0

def is_zero(v):
    return (v & ((1 << (mw + ew)) - 1)) == 0

# Only mask ±0 differences for max/min where IEEE 754 allows either sign
mask_zero_sign = op in ("max", "min")

with open(f1, 'rb') as f: d1 = f.read()
with open(f2, 'rb') as f: d2 = f.read()

assert len(d1) == len(d2), f'size: {len(d1)} vs {len(d2)}'
n = len(d1) // 2
bad = 0
for i in range(n):
    v1 = struct.unpack_from('<H', d1, i*2)[0]
    v2 = struct.unpack_from('<H', d2, i*2)[0]
    if v1 != v2:
        if is_nan(v1) and is_nan(v2): continue
        if mask_zero_sign and is_zero(v1) and is_zero(v2): continue
        bad += 1
        if bad <= 3:
            print(f'  idx={i}: flocq={v1} symfpu={v2}', file=sys.stderr)
print(f'{bad} {n}')
