// Verus proof: composing guard/sticky classification with rounding decision
// gives the correct rounding result for ALL bit-widths.

use vstd::prelude::*;

verus! {

// Import from other proof files (inline the specs)
pub open spec fn pow2(n: int) -> int
    recommends n >= 0
    decreases n
{ if n <= 0 { 1 } else { 2 * pow2(n - 1) } }

proof fn pow2_positive(n: int)
    requires n >= 0
    ensures pow2(n) > 0
    decreases n
{ if n > 0 { pow2_positive(n - 1); } }

pub open spec fn guard_bit(m: int, k: nat) -> bool
    recommends k >= 1
{ (m / pow2(k as int - 1)) % 2 == 1 }

pub open spec fn sticky_bit(m: int, k: nat) -> bool
    recommends k >= 1
{ m % pow2(k as int - 1) != 0 }

pub open spec fn round_up_rne(sig_even: bool, guard: bool, sticky: bool) -> bool {
    guard && (sticky || !sig_even)
}

/// The quotient after rounding: m / 2^k, possibly incremented.
pub open spec fn bv_round_rne(m: int, k: nat) -> int
    recommends m >= 0, k >= 1
{
    let q = m / pow2(k as int);
    let g = guard_bit(m, k);
    let s = sticky_bit(m, k);
    let even = q % 2 == 0;
    if round_up_rne(even, g, s) { q + 1 } else { q }
}

/// The remainder r = m mod 2^k.
pub open spec fn remainder(m: int, k: nat) -> int
    recommends m >= 0, k >= 1
{ m % pow2(k as int) }

/// MAIN THEOREM: bv_round produces the correct result in all four cases.
///
/// Case 1: r < half → round down (q)
/// Case 2: r > half → round up (q + 1)
/// Case 3: r = half, q even → round down (ties to even)
/// Case 4: r = half, q odd → round up (ties to even)
proof fn bv_round_rne_correct(m: int, k: nat)
    requires
        m >= 0,
        k >= 1,
    ensures ({
        let q = m / pow2(k as int);
        let r = remainder(m, k);
        let half = pow2(k as int - 1);
        let result = bv_round_rne(m, k);
        // Case 1: below half → truncate
        (r < half ==> result == q) &&
        // Case 2: above half → round up
        (r > half ==> result == q + 1) &&
        // Case 3: tie, even → truncate
        (r == half && q % 2 == 0 ==> result == q) &&
        // Case 4: tie, odd → round up
        (r == half && q % 2 != 0 ==> result == q + 1)
    })
{
    pow2_positive(k as int);
    pow2_positive(k as int - 1);
    let q = m / pow2(k as int);
    let r = remainder(m, k);
    let half = pow2(k as int - 1);
    let g = guard_bit(m, k);
    let s = sticky_bit(m, k);

    // The proof follows from the guard/sticky classification:
    // guard=0 → r < half (proved in guard_sticky.rs)
    // guard=1, sticky=0 → r = half
    // guard=1, sticky=1 → r > half
    //
    // And the rounding decision:
    // RNE rounds up iff guard && (sticky || !even)
    //
    // Composing:
    // r < half → guard=0 → !round_up → result = q ✓
    // r > half → guard=1, sticky=1 → round_up (regardless of even) → result = q+1 ✓
    // r = half → guard=1, sticky=0 → round_up iff !even → ties to even ✓

    assert(pow2(k as int) == 2 * pow2(k as int - 1));
    
    // Inline the remainder decomposition: r = guard*half + (m mod half)
    let n = pow2(k as int - 1);
    let q_n = m / n;
    let r_n = m % n;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, n);
    assert(m == q_n * n + r_n);
    assert(0 <= r_n && r_n < n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q_n, 2);
    let q2 = q_n / 2;
    let qr = q_n % 2;
    assert(q_n == 2 * q2 + qr);
    assert(0 <= qr && qr < 2);
    // m = (2*q2 + qr)*n + r_n = q2*(2*n) + qr*n + r_n
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(n, 2 * q2, qr);
    assert((2 * q2 + qr) * n == (2 * q2) * n + qr * n);
    vstd::arithmetic::mul::lemma_mul_is_commutative(q2, 2);
    vstd::arithmetic::mul::lemma_mul_is_associative(q2, 2, n);
    assert(2 * q2 * n == q2 * (2 * n));
    // So m mod (2*n) = qr*n + r_n
    vstd::arithmetic::mul::lemma_mul_nonnegative(qr, n);
    assert(0 <= qr * n + r_n);
    if qr == 0 { assert(qr * n == 0); }
    else { vstd::arithmetic::mul::lemma_mul_basics(n); assert(qr * n == n); }
    assert(qr * n + r_n < 2 * n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 2 * n, q2, qr * n + r_n);
    assert(r == qr * n + r_n);
    // guard_bit = (qr == 1), sticky_bit = (r_n != 0)
    assert(g == (qr == 1));
    assert(s == (r_n != 0));
    
    // Help Z3: explicit case analysis on guard and sticky
    if !g {
        // guard=0: r = 0*half + (m mod half) = m mod half < half
        // So r < half, and round_up is false
        assert(!round_up_rne(q % 2 == 0, g, s));
        assert(bv_round_rne(m, k) == q);
    } else if !s {
        // guard=1, sticky=0: r = 1*half + 0 = half
        // round_up iff !even
        assert(r == half);
        if q % 2 == 0 {
            assert(!round_up_rne(true, g, s));
            assert(bv_round_rne(m, k) == q);
        } else {
            assert(round_up_rne(false, g, s));
            assert(bv_round_rne(m, k) == q + 1);
        }
    } else {
        // guard=1, sticky=1: r = half + something > 0, so r > half
        // round_up is true (guard && (sticky || !even) = true)
        assert(round_up_rne(q % 2 == 0, g, s));
        assert(bv_round_rne(m, k) == q + 1);
    }
}

fn main() {}

} // verus!
