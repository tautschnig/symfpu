/*
** ieee754_arithmetic.h
**
** Independent IEEE 754 multiply reference using exact integer arithmetic
** in Z3 BV. Handles normal, subnormal, overflow, underflow, and all
** rounding modes.
*/

#ifndef IEEE754_ARITHMETIC_H
#define IEEE754_ARITHMETIC_H

#include <z3++.h>
#include <cassert>
#include <cstdint>
#include "ieee754_reference.h"

namespace ieee754_ref {

inline z3::expr ref_multiply(z3::context &c, const format &fmt,
                             const z3::expr &rm_expr,
                             const z3::expr &a, const z3::expr &b) {
  unsigned E = (unsigned)fmt.E;
  unsigned S = (unsigned)fmt.S;
  unsigned bias = (unsigned)fmt.bias();
  unsigned max_exp_bits = (1u << E) - 1;

  z3::expr a_sign = get_sign(c, fmt, a);
  z3::expr b_sign = get_sign(c, fmt, b);
  z3::expr a_exp = get_exponent(c, fmt, a);
  z3::expr b_exp = get_exponent(c, fmt, b);
  z3::expr a_sig = get_significand(c, fmt, a);
  z3::expr b_sig = get_significand(c, fmt, b);
  z3::expr result_sign = a_sign ^ b_sign;

  // Special cases
  z3::expr a_nan = is_nan(c, fmt, a), b_nan = is_nan(c, fmt, b);
  z3::expr a_inf = is_inf(c, fmt, a), b_inf = is_inf(c, fmt, b);
  z3::expr a_zero = is_zero(c, fmt, a), b_zero = is_zero(c, fmt, b);
  z3::expr is_result_nan = a_nan || b_nan || (a_inf && b_zero) || (a_zero && b_inf);
  z3::expr is_result_inf = !is_result_nan && (a_inf || b_inf);
  z3::expr is_result_zero = !is_result_nan && !is_result_inf && (a_zero || b_zero);

  // Full significand with hidden bit (S bits)
  z3::expr a_full = z3::ite(a_exp == c.bv_val(0, E),
    z3::concat(c.bv_val(0, 1), a_sig), z3::concat(c.bv_val(1, 1), a_sig));
  z3::expr b_full = z3::ite(b_exp == c.bv_val(0, E),
    z3::concat(c.bv_val(0, 1), b_sig), z3::concat(c.bv_val(1, 1), b_sig));

  // Unbiased exponents (signed, wide)
  unsigned W = E + S + 4;
  z3::expr a_ubexp = z3::ite(a_exp == c.bv_val(0, E),
    c.bv_val((uint64_t)(int64_t)(1 - (int64_t)bias), W),
    z3::zext(a_exp, W - E) - c.bv_val((uint64_t)bias, W));
  z3::expr b_ubexp = z3::ite(b_exp == c.bv_val(0, E),
    c.bv_val((uint64_t)(int64_t)(1 - (int64_t)bias), W),
    z3::zext(b_exp, W - E) - c.bv_val((uint64_t)bias, W));

  // Exact product: 2S bits
  unsigned P = 2 * S;
  z3::expr product = z3::zext(a_full, S) * z3::zext(b_full, S);
  z3::expr prod_exp = z3::sext(a_ubexp, 1) + z3::sext(b_ubexp, 1);
  unsigned PEW = W + 1;

  // Normalize: if top bit set, product is in [2^(2S-1), 2^(2S)), exp += 1
  // Otherwise shift left by 1 to put leading 1 at bit P-1
  z3::expr top_bit = product.extract(P - 1, P - 1) == c.bv_val(1, 1);
  z3::expr norm_product = z3::ite(top_bit, product, product + product);
  z3::expr norm_exp = z3::ite(top_bit,
    prod_exp + c.bv_val(1, PEW), prod_exp);

  // Now norm_product has leading 1 at bit P-1
  // Need to round to S bits, discarding K = P - S bits
  unsigned K = P - S;
  z3::expr neg = result_sign == c.bv_val(1, 1);

  // For normal results: round at position K
  // For subnormal results: round at position K + sub_shift
  int64_t min_normal = 1 - (int64_t)bias;
  int64_t min_subnormal = min_normal - ((int64_t)S - 2);
  int64_t max_normal = (int64_t)bias;

  z3::expr is_subnormal = z3::slt(norm_exp, c.bv_val((uint64_t)min_normal, PEW));
  z3::expr sub_shift = c.bv_val((uint64_t)min_normal, PEW) - norm_exp; // >= 1 when subnormal

  // Effective shift: K for normal, K + sub_shift for subnormal
  // Clamp sub_shift to avoid shifting more than P bits
  z3::expr eff_sub_shift = z3::ite(is_subnormal, sub_shift, c.bv_val(0, PEW));
  z3::expr total_shift_wide = c.bv_val((uint64_t)K, PEW) + eff_sub_shift;

  // Convert to P-bit shift amount (clamp to P to avoid UB)
  z3::expr max_shift = c.bv_val((uint64_t)P, PEW);
  z3::expr clamped = z3::ite(z3::ugt(total_shift_wide, max_shift), max_shift, total_shift_wide);
  z3::expr shift_amt = clamped.extract(P > 8 ? P - 1 : 7, 0);
  unsigned SAW = shift_amt.get_sort().bv_size();

  // Extract rounded significand, guard, sticky from norm_product
  z3::expr wide_shift = z3::zext(shift_amt, P - SAW);
  z3::expr shifted = z3::lshr(norm_product, wide_shift);
  z3::expr trunc_sig = shifted.extract(S - 1, 0);

  // Guard bit: the bit just below the truncation point
  z3::expr guard_shifted = z3::lshr(norm_product, z3::zext(shift_amt, P - SAW) - c.bv_val(1, P));
  z3::expr guard = guard_shifted.extract(0, 0) == c.bv_val(1, 1);

  // Sticky: OR of all bits below guard
  z3::expr sticky_mask = z3::shl(c.bv_val(1, P), wide_shift - c.bv_val(1, P)) - c.bv_val(1, P);
  z3::expr sticky = (norm_product & sticky_mask) != c.bv_val(0, P);

  // Handle edge case: total_shift >= P means everything is sticky
  z3::expr all_shifted = z3::uge(total_shift_wide, max_shift);
  z3::expr eff_guard = z3::ite(all_shifted, c.bool_val(false), guard);
  z3::expr eff_sticky = z3::ite(all_shifted, norm_product != c.bv_val(0, P), sticky);
  z3::expr eff_trunc = z3::ite(all_shifted, c.bv_val(0, S), trunc_sig);

  z3::expr sig_even = eff_trunc.extract(0, 0) == c.bv_val(0, 1);

  // Rounding decision
  z3::expr round_up =
    ((rm_expr == c.bv_val(0, 3)) && eff_guard && (eff_sticky || !sig_even)) ||
    ((rm_expr == c.bv_val(1, 3)) && eff_guard) ||
    ((rm_expr == c.bv_val(2, 3)) && !neg && (eff_guard || eff_sticky)) ||
    ((rm_expr == c.bv_val(3, 3)) && neg && (eff_guard || eff_sticky));

  z3::expr rounded = z3::ite(round_up, eff_trunc + c.bv_val(1, S), eff_trunc);

  // Final exponent for the result
  z3::expr final_exp = z3::ite(is_subnormal,
    c.bv_val((uint64_t)min_normal, PEW), // subnormal: exponent is min_normal
    norm_exp);

  // Check if rounding caused significand overflow (carry into hidden bit)
  z3::expr sig_ov = round_up && (eff_trunc == z3::expr(c, Z3_mk_bvnot(c, c.bv_val(0, S))));
  z3::expr result_exp = z3::ite(sig_ov, final_exp + c.bv_val(1, PEW), final_exp);
  z3::expr result_sig = z3::ite(sig_ov,
    z3::concat(c.bv_val(1, 1), c.bv_val(0, S - 1)), rounded);

  // Overflow/underflow
  z3::expr overflow = z3::sgt(result_exp, c.bv_val((uint64_t)max_normal, PEW));
  z3::expr underflow = rounded == c.bv_val(0, S) && !sig_ov;

  // Pack normal result
  z3::expr biased = result_exp + c.bv_val((uint64_t)bias, PEW);
  z3::expr packed_exp = biased.extract(E - 1, 0);
  z3::expr packed_sig = result_sig.extract(S - 2, 0);
  z3::expr is_sub_result = z3::slt(result_exp, c.bv_val((uint64_t)min_normal, PEW));
  z3::expr norm_packed = z3::ite(is_sub_result,
    make_packed(c, fmt, result_sign, c.bv_val(0, E), result_sig.extract(S - 2, 0)),
    make_packed(c, fmt, result_sign, packed_exp, packed_sig));

  // Overflow result
  z3::expr return_inf =
    (rm_expr == c.bv_val(0, 3)) || (rm_expr == c.bv_val(1, 3)) ||
    ((rm_expr == c.bv_val(2, 3)) && !neg) || ((rm_expr == c.bv_val(3, 3)) && neg);
  z3::expr ov_result = z3::ite(return_inf, make_inf(c, fmt, result_sign),
    make_packed(c, fmt, result_sign, c.bv_val((uint64_t)(max_exp_bits - 1), E),
      z3::expr(c, Z3_mk_bvnot(c, c.bv_val(0, S - 1)))));

  // Underflow result
  z3::expr return_zero =
    (rm_expr == c.bv_val(0, 3)) || (rm_expr == c.bv_val(1, 3)) ||
    (rm_expr == c.bv_val(4, 3)) ||
    ((rm_expr == c.bv_val(2, 3)) && neg) || ((rm_expr == c.bv_val(3, 3)) && !neg);
  z3::expr uf_result = z3::ite(return_zero, make_zero(c, fmt, result_sign),
    make_packed(c, fmt, result_sign, c.bv_val(0, E), c.bv_val(1, S - 1)));

  return z3::ite(is_result_nan, make_nan(c, fmt),
         z3::ite(is_result_inf, make_inf(c, fmt, result_sign),
         z3::ite(is_result_zero, make_zero(c, fmt, result_sign),
         z3::ite(overflow, ov_result,
         z3::ite(underflow, uf_result,
         norm_packed)))));
}

} // namespace ieee754_ref
#endif
