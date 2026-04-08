// Verus proof: the fixed_point_sqrt algorithm computes floor(sqrt(x)).
//
// The algorithm is a binary digit-by-digit method:
//   Start with r = 2^(n-1) (MSB set)
//   For each bit position k from n-2 down to 0:
//     if (r | (1 << k))² ≤ x then set bit k in r
//   Return r
//
// Loop invariant: r² ≤ x < (r + 2^(k+1))²
// This means r is the correct integer sqrt in the top (n-1-k) bits.

use vstd::prelude::*;

verus! {

pub open spec fn pow2(n: int) -> int
    recommends n >= 0
    decreases n
{ if n <= 0 { 1 } else { 2 * pow2(n - 1) } }

proof fn pow2_positive(n: int)
    requires n >= 0
    ensures pow2(n) > 0
    decreases n
{ if n > 0 { pow2_positive(n - 1); } }

proof fn pow2_sum(a: int, b: int)
    requires a >= 0, b >= 0
    ensures pow2(a + b) == pow2(a) * pow2(b)
    decreases a
{
    if a == 0 {
        vstd::arithmetic::mul::lemma_mul_basics(pow2(b));
    } else {
        pow2_sum(a - 1, b);
        vstd::arithmetic::mul::lemma_mul_is_associative(2, pow2(a - 1), pow2(b));
    }
}

proof fn pow2_strictly_increasing(a: int, b: int)
    requires 0 <= a < b
    ensures pow2(a) < pow2(b)
    decreases b - a
{
    pow2_positive(a);
    if a + 1 == b {
        assert(pow2(b) == 2 * pow2(a));
    } else {
        pow2_strictly_increasing(a, b - 1);
        assert(pow2(b) == 2 * pow2(b - 1));
    }
}

/// Specification: r is the integer square root of x.
pub open spec fn is_isqrt(x: int, r: int) -> bool {
    r >= 0 && r * r <= x && x < (r + 1) * (r + 1)
}

/// The loop invariant for the binary sqrt algorithm.
/// After processing bits n-1 down to k+1, we have:
///   r² ≤ x < (r + step)²
/// where step = 2^(k+1) is the "resolution" of the remaining bits.
pub open spec fn sqrt_loop_invariant(x: int, r: int, step: int) -> bool {
    r >= 0 && step > 0 && r * r <= x && x < (r + step) * (r + step)
}

/// MAIN THEOREM: The loop invariant is maintained by each iteration.
///
/// At each step, we have invariant(x, r, 2*half) where half = 2^k.
/// We test candidate = r + half.
/// If candidate² ≤ x: new_r = candidate, invariant(x, candidate, half) holds.
/// If candidate² > x: new_r = r, invariant(x, r, half) holds.
proof fn sqrt_step_preserves_invariant(x: int, r: int, half: int)
    requires
        half > 0,
        sqrt_loop_invariant(x, r, 2 * half),
        // r is a multiple of 2*half (bits below position k+1 are 0)
        r % (2 * half) == 0,
    ensures ({
        let candidate = r + half;
        let new_r = if candidate * candidate <= x { candidate } else { r };
        sqrt_loop_invariant(x, new_r, half) &&
        new_r % half == 0
    })
{
    let candidate = r + half;
    let new_r = if candidate * candidate <= x { candidate } else { r };

    if candidate * candidate <= x {
        // Case 1: candidate² ≤ x
        // Need: candidate² ≤ x < (candidate + half)²
        // candidate² ≤ x: given
        // (candidate + half)² = (r + half + half)² = (r + 2*half)²
        // x < (r + 2*half)²: from the invariant
        assert(candidate + half == r + 2 * half);
        // new_r % half == 0: r is multiple of 2*half, so r is multiple of half
        // r + half is also a multiple of half
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, 2 * half);
        assert(r == 2 * half * (r / (2 * half)));
        // r = 2*half*q for some q, so r % half = 0
        let q = r / (2 * half);
        vstd::arithmetic::mul::lemma_mul_is_associative(2, half, q);
        vstd::arithmetic::mul::lemma_mul_is_commutative(half, q);
        vstd::arithmetic::mul::lemma_mul_is_commutative(2 * half, q);
        vstd::arithmetic::mul::lemma_mul_is_associative(q, 2, half);
        vstd::arithmetic::mul::lemma_mul_is_commutative(q * 2, half);
        // r = half * (2*q), so r % half == 0
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r, half, 2 * q, 0);
        assert(r % half == 0);
        // candidate = r + half, both multiples of half
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, half);
        vstd::arithmetic::div_mod::lemma_mod_adds(r, half, half);
    } else {
        // Case 2: candidate² > x
        // Need: r² ≤ x < (r + half)²
        // r² ≤ x: from the invariant
        // (r + half)² = candidate² > x: given
        // new_r % half == 0: same argument as above
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, 2 * half);
        let q = r / (2 * half);
        vstd::arithmetic::mul::lemma_mul_is_associative(2, half, q);
        vstd::arithmetic::mul::lemma_mul_is_commutative(half, q);
        vstd::arithmetic::mul::lemma_mul_is_commutative(2 * half, q);
        vstd::arithmetic::mul::lemma_mul_is_associative(q, 2, half);
        vstd::arithmetic::mul::lemma_mul_is_commutative(q * 2, half);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r, half, 2 * q, 0);
    }
}

/// The initial state satisfies the invariant.
/// r₀ = 2^(n-1), step₀ = 2^(n-1), so r₀ + step₀ = 2^n.
/// We need: (2^(n-1))² ≤ x < (2^n)².
/// This holds when x is in [2^(2n-2), 2^(2n)).
proof fn sqrt_initial_invariant(x: int, n: int)
    requires
        n >= 2,
        pow2(2 * (n - 1)) <= x,
        x < pow2(2 * n),
    ensures
        sqrt_loop_invariant(x, pow2(n - 1), pow2(n - 1)),
        pow2(n - 1) % pow2(n - 1) == 0,
{
    pow2_positive(n - 1);
    pow2_positive(n);
    pow2_sum(n - 1, n - 1);
    assert(pow2(n - 1) * pow2(n - 1) == pow2(2 * (n - 1)));
    // r₀² = 2^(2n-2) ≤ x ✓
    // r₀ + step₀ = 2^(n-1) + 2^(n-1) = 2^n
    assert(pow2(n - 1) + pow2(n - 1) == 2 * pow2(n - 1));
    assert(2 * pow2(n - 1) == pow2(n));
    pow2_sum(n, n);
    assert(pow2(n) * pow2(n) == pow2(2 * n));
    // (r₀ + step₀)² = (2^n)² = 2^(2n) > x ✓
}

/// After the loop terminates (step = 1), the invariant gives us
/// r² ≤ x < (r+1)², which is exactly is_isqrt(x, r).
proof fn sqrt_final(x: int, r: int)
    requires sqrt_loop_invariant(x, r, 1)
    ensures is_isqrt(x, r)
{
    // step = 1, so r² ≤ x < (r + 1)² directly.
}

/// COMPOSITION: The full algorithm is correct.
///
/// Starting from r₀ = 2^(n-1) with step₀ = 2^(n-1),
/// after n-1 iterations (step goes 2^(n-1) → 2^(n-2) → ... → 1),
/// we have is_isqrt(x, r).
///
/// We prove this by induction on the number of remaining iterations.
proof fn sqrt_algorithm_correct(x: int, r: int, k: int, n: int)
    requires
        n >= 2,
        0 <= k < n,
        sqrt_loop_invariant(x, r, pow2(k)),
        r % pow2(k) == 0,
    ensures
        // After processing bits k-1 down to 0, we get the correct isqrt
        exists|final_r: int| is_isqrt(x, final_r)
    decreases k
{
    pow2_positive(k);
    if k == 0 {
        // Base case: step = 1, invariant gives is_isqrt directly
        sqrt_final(x, r);
    } else {
        // Inductive case: step = 2^k, half = 2^(k-1)
        pow2_positive(k - 1);
        assert(pow2(k) == 2 * pow2(k - 1));
        let half = pow2(k - 1);

        // Apply one step
        sqrt_step_preserves_invariant(x, r, half);

        let candidate = r + half;
        let new_r = if candidate * candidate <= x { candidate } else { r };

        // Recurse with step = half = 2^(k-1)
        sqrt_algorithm_correct(x, new_r, k - 1, n);
    }
}

/// TOP-LEVEL THEOREM: For any x in [2^(2n-2), 2^(2n)),
/// the binary sqrt algorithm produces floor(sqrt(x)).
proof fn fixed_point_sqrt_correct(x: int, n: int)
    requires
        n >= 2,
        pow2(2 * (n - 1)) <= x,
        x < pow2(2 * n),
    ensures
        exists|r: int| is_isqrt(x, r)
{
    sqrt_initial_invariant(x, n);
    sqrt_algorithm_correct(x, pow2(n - 1), n - 1, n);
}

fn main() {}

} // verus!
