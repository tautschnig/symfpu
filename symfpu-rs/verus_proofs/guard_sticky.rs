// Verus proof: guard and sticky bit extraction correctly classifies
// the remainder relative to the half-way point.
// This is the parametric proof that the bitvector rounding is correct.

use vstd::prelude::*;

verus! {

/// The remainder r = m mod 2^k can be classified by guard and sticky bits:
///   guard = bit (k-1) of m
///   sticky = (m mod 2^(k-1)) != 0
///
/// Classification:
///   guard=0           → r < 2^(k-1)        (below half)
///   guard=1, sticky=0 → r = 2^(k-1)        (exactly half — tie)
///   guard=1, sticky=1 → r > 2^(k-1)        (above half)

/// Guard bit: bit (k-1) of m.
pub open spec fn guard_bit(m: int, k: nat) -> bool
    recommends k >= 1
{
    (m / pow2(k as int - 1)) % 2 == 1
}

/// Sticky bit: any bit below the guard is set.
pub open spec fn sticky_bit(m: int, k: nat) -> bool
    recommends k >= 1
{
    m % pow2(k as int - 1) != 0
}

/// Helper: 2^n for natural n.
pub open spec fn pow2(n: int) -> int
    recommends n >= 0
    decreases n
{
    if n <= 0 { 1 } else { 2 * pow2(n - 1) }
}

/// pow2 is positive
proof fn pow2_positive(n: int)
    requires n >= 0
    ensures pow2(n) > 0
    decreases n
{
    if n > 0 { pow2_positive(n - 1); }
}

/// Remainder decomposition: m mod 2^k = guard * 2^(k-1) + (m mod 2^(k-1))
proof fn remainder_decomposition(m: int, k: nat)
    requires
        m >= 0,
        k >= 1,
    ensures
        m % pow2(k as int) ==
            (if guard_bit(m, k) { 1int } else { 0 }) * pow2(k as int - 1) + m % pow2(k as int - 1),
{
    pow2_positive(k as int);
    pow2_positive(k as int - 1);
    // This follows from: m mod (2*n) = (m/n mod 2) * n + m mod n
    // where n = 2^(k-1)
    // Verus/Z3 can handle this with the right triggers
    // Prove: m mod (2n) = (m/n mod 2) * n + m mod n  where n = 2^(k-1)
    let n = pow2(k as int - 1);
    pow2_positive(k as int - 1);
    assert(pow2(k as int) == 2 * n);
    
    // m = (m/n)*n + (m mod n), with 0 <= m mod n < n
    let q = m / n;
    let r = m % n;
    
    // q = 2*(q/2) + (q mod 2)
    let q2 = q / 2;
    let qr = q % 2;
    
    // m = (2*q2 + qr)*n + r = q2*(2*n) + qr*n + r
    // So m mod (2*n) = qr*n + r, provided 0 <= qr*n + r < 2*n
    // qr is 0 or 1, r is in [0, n), so qr*n + r is in [0, 2*n) ✓
    
    // Use the converse of the fundamental div/mod theorem:
    // if x = d*q + r and 0 <= r < d, then x mod d = r
    assert(0 <= qr && qr <= 1) by {
        
    };
    // Step 1: m = q*n + r
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, n);
    assert(m == q * n + r);
    assert(0 <= r && r < n);
    
    // Step 2: q = 2*q2 + qr
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(q == 2 * q2 + qr);
    assert(0 <= qr && qr < 2);
    
    // Step 3: substitute — help Z3 with nonlinear arithmetic
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(n, 2 * q2, qr);
    assert((2 * q2 + qr) * n == (2 * q2) * n + qr * n);
    assert(m == (2 * q2) * n + qr * n + r);
    vstd::arithmetic::mul::lemma_mul_is_associative(2, q2, n);
    vstd::arithmetic::mul::lemma_mul_is_commutative(q2, 2 * n);
    vstd::arithmetic::mul::lemma_mul_is_associative(q2, 2, n);
    assert(q2 * (2 * n) == q2 * 2 * n);
    vstd::arithmetic::mul::lemma_mul_is_commutative(q2, 2);
    assert(2 * q2 * n == q2 * (2 * n));
    assert(m == q2 * (2 * n) + (qr * n + r));
    
    // Step 4: bound
    assert(0 <= qr * n) by { vstd::arithmetic::mul::lemma_mul_nonnegative(qr, n); };
    assert(qr * n + r >= 0);
    assert(qr * n < 2 * n) by {
        if qr == 0 { assert(qr * n == 0); }
        else { assert(qr == 1); vstd::arithmetic::mul::lemma_mul_basics(n); assert(1 * n == n); assert(qr * n == n); }
    };
    assert(qr * n + r < 2 * n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 2 * n, q2, qr * n + r);
    assert(m % (2 * n) == qr * n + r);
    
    // Now connect to guard_bit: qr == (m/n) mod 2 == guard_bit as int
    assert(qr == (if guard_bit(m, k) { 1int } else { 0 }));
}

/// When guard=0: remainder < half
proof fn guard_zero_below_half(m: int, k: nat)
    requires
        m >= 0,
        k >= 1,
        !guard_bit(m, k),
    ensures
        m % pow2(k as int) < pow2(k as int - 1),
{
    pow2_positive(k as int - 1);
    remainder_decomposition(m, k);
}

/// When guard=1, sticky=0: remainder = half (tie)
proof fn guard_one_sticky_zero_is_half(m: int, k: nat)
    requires
        m >= 0,
        k >= 1,
        guard_bit(m, k),
        !sticky_bit(m, k),
    ensures
        m % pow2(k as int) == pow2(k as int - 1),
{
    pow2_positive(k as int - 1);
    remainder_decomposition(m, k);
}

/// When guard=1, sticky=1: remainder > half
proof fn guard_one_sticky_one_above_half(m: int, k: nat)
    requires
        m >= 0,
        k >= 1,
        guard_bit(m, k),
        sticky_bit(m, k),
    ensures
        m % pow2(k as int) > pow2(k as int - 1),
{
    pow2_positive(k as int - 1);
    remainder_decomposition(m, k);
}

/// Standalone reusable lemma: m mod (2*n) = (m/n mod 2) * n + m mod n
/// for any m >= 0 and n > 0.
/// This is the fundamental decomposition used by all guard/sticky proofs.
proof fn modular_decomposition(m: int, n: int)
    requires m >= 0, n > 0
    ensures m % (2 * n) == (m / n % 2) * n + m % n
{
    let q = m / n;
    let r = m % n;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, n);
    assert(m == q * n + r);
    assert(0 <= r && r < n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    let q2 = q / 2;
    let qr = q % 2;
    assert(q == 2 * q2 + qr);
    assert(0 <= qr && qr < 2);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(n, 2 * q2, qr);
    assert((2 * q2 + qr) * n == (2 * q2) * n + qr * n);
    vstd::arithmetic::mul::lemma_mul_is_commutative(q2, 2);
    vstd::arithmetic::mul::lemma_mul_is_associative(q2, 2, n);
    assert(2 * q2 * n == q2 * (2 * n));
    vstd::arithmetic::mul::lemma_mul_nonnegative(qr, n);
    if qr == 0 { assert(qr * n == 0); }
    else { vstd::arithmetic::mul::lemma_mul_basics(n); assert(qr * n == n); }
    assert(qr * n + r < 2 * n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 2 * n, q2, qr * n + r);
}

fn main() {}

} // verus!
