#!/usr/bin/env python3
"""run_binary16.py — Run binary16 binary ops with streaming comparison (no huge temp files)."""
import subprocess, struct, sys, os, time
from concurrent.futures import ProcessPoolExecutor, as_completed

MW, EW = 10, 5
PW = 1 + EW + MW
N = 1 << PW  # 65536
MAX_EXP = (1 << EW) - 1
CHUNK = 65536 * 2  # bytes per row (65536 values × 2 bytes)

def is_nan(v):
    return ((v >> MW) & MAX_EXP) == MAX_EXP and (v & ((1 << MW) - 1)) != 0

def is_zero(v):
    return (v & ((1 << (MW + EW)) - 1)) == 0

def verify_op(op, rm):
    """Run flocq and symfpu, compare row by row via pipes."""
    label = f"{op} rm={rm}"
    t0 = time.time()
    
    fp = subprocess.Popen(['./flocq_table', str(MW), str(EW), op, str(rm)],
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    sp = subprocess.Popen(['./symfpu_table', str(MW), str(EW), op, str(rm)],
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    
    total = 0
    bad = 0
    while True:
        fd = fp.stdout.read(CHUNK)
        sd = sp.stdout.read(CHUNK)
        if not fd and not sd:
            break
        if len(fd) != len(sd):
            return label, -1, 0, time.time() - t0  # size mismatch
        n = len(fd) // 2
        for i in range(n):
            fv = struct.unpack_from('<H', fd, i*2)[0]
            sv = struct.unpack_from('<H', sd, i*2)[0]
            if fv != sv and not (is_nan(fv) and is_nan(sv)) and not (is_zero(fv) and is_zero(sv)):
                bad += 1
        total += n
    
    fp.wait()
    sp.wait()
    return label, bad, total, time.time() - t0

def main():
    jobs = []
    for op in ['add', 'mul', 'div']:
        for rm in range(5):
            if op == 'add' and rm == 0:
                continue  # already done
            jobs.append((op, str(rm)))
    
    max_parallel = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    print(f"Running {len(jobs)} binary16 binary op verifications, {max_parallel} parallel")
    print(f"Each: {N}×{N} = {N*N:,} entries (~{N*N*2/1e9:.1f}GB)")
    print()
    
    results = []
    with ProcessPoolExecutor(max_workers=max_parallel) as pool:
        futures = {pool.submit(verify_op, op, rm): (op, rm) for op, rm in jobs}
        for future in as_completed(futures):
            label, bad, total, elapsed = future.result()
            if bad == 0:
                print(f"  ✓ {label}: PASS ({total:,} entries, {elapsed/3600:.1f}h)")
            elif bad == -1:
                print(f"  ✗ {label}: SIZE MISMATCH")
            else:
                print(f"  ✗ {label}: {bad} diffs / {total:,}")
            results.append((label, bad, total, elapsed))
    
    print()
    passed = sum(1 for _, b, _, _ in results if b == 0)
    failed = sum(1 for _, b, _, _ in results if b != 0)
    print(f"PASS: {passed}  FAIL: {failed}")
    
    # Write results file
    with open('binary16_results.txt', 'w') as f:
        for label, bad, total, elapsed in sorted(results):
            status = "PASS" if bad == 0 else f"FAIL({bad})"
            f.write(f"{label}: {status} ({total:,} entries, {elapsed/3600:.1f}h)\n")

if __name__ == '__main__':
    main()
