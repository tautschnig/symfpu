/*
** ieee754_reference.h
**
** An independent IEEE 754 reference implementation in pure Z3 bit-vectors.
** Written to be as simple and obviously correct as possible.
** No optimizations — clarity is the only goal.
**
** This serves as the specification against which symfpu is verified.
**
** IEEE 754 defines:
**   packed format: [sign:1][exponent:E][significand:S-1]  (S includes hidden bit)
**   bias = 2^(E-1) - 1
**   value:
**     if exp == 0 and sig == 0:        (-1)^sign * 0
**     if exp == 0 and sig != 0:        (-1)^sign * 2^(1-bias) * (0.sig)     (subnormal)
**     if 0 < exp < 2^E-1:             (-1)^sign * 2^(exp-bias) * (1.sig)   (normal)
**     if exp == 2^E-1 and sig == 0:    (-1)^sign * infinity
**     if exp == 2^E-1 and sig != 0:    NaN
*/

#ifndef IEEE754_REFERENCE_H
#define IEEE754_REFERENCE_H

#include <z3++.h>
#include <cassert>
#include <cstdint>
#include <string>

namespace ieee754_ref {

using bwt = uint64_t;

struct format {
  bwt E; // exponent bits
  bwt S; // significand bits (including hidden bit)
  bwt packed_width() const { return 1 + E + (S - 1); }
  bwt bias() const { return (1ULL << (E - 1)) - 1; }
};

// Extract fields from a packed IEEE 754 float
inline z3::expr get_sign(z3::context &c, const format &fmt, const z3::expr &packed) {
  bwt top = fmt.packed_width() - 1;
  return packed.extract(top, top);
}

inline z3::expr get_exponent(z3::context &c, const format &fmt, const z3::expr &packed) {
  bwt top = fmt.packed_width() - 2;
  bwt bot = fmt.S - 1;
  return packed.extract(top, bot);
}

inline z3::expr get_significand(z3::context &c, const format &fmt, const z3::expr &packed) {
  return packed.extract(fmt.S - 2, 0);
}

// Classification predicates
inline z3::expr is_zero(z3::context &c, const format &fmt, const z3::expr &packed) {
  z3::expr exp = get_exponent(c, fmt, packed);
  z3::expr sig = get_significand(c, fmt, packed);
  return (exp == c.bv_val(0, fmt.E)) && (sig == c.bv_val(0, fmt.S - 1));
}

inline z3::expr is_subnormal(z3::context &c, const format &fmt, const z3::expr &packed) {
  z3::expr exp = get_exponent(c, fmt, packed);
  z3::expr sig = get_significand(c, fmt, packed);
  return (exp == c.bv_val(0, fmt.E)) && (sig != c.bv_val(0, fmt.S - 1));
}

inline z3::expr is_normal(z3::context &c, const format &fmt, const z3::expr &packed) {
  z3::expr exp = get_exponent(c, fmt, packed);
  bwt max_exp = (1ULL << fmt.E) - 1;
  return (exp != c.bv_val(0, fmt.E)) && (exp != c.bv_val(max_exp, fmt.E));
}

inline z3::expr is_inf(z3::context &c, const format &fmt, const z3::expr &packed) {
  z3::expr exp = get_exponent(c, fmt, packed);
  z3::expr sig = get_significand(c, fmt, packed);
  bwt max_exp = (1ULL << fmt.E) - 1;
  return (exp == c.bv_val(max_exp, fmt.E)) && (sig == c.bv_val(0, fmt.S - 1));
}

inline z3::expr is_nan(z3::context &c, const format &fmt, const z3::expr &packed) {
  z3::expr exp = get_exponent(c, fmt, packed);
  z3::expr sig = get_significand(c, fmt, packed);
  bwt max_exp = (1ULL << fmt.E) - 1;
  return (exp == c.bv_val(max_exp, fmt.E)) && (sig != c.bv_val(0, fmt.S - 1));
}

inline z3::expr is_negative(z3::context &c, const format &fmt, const z3::expr &packed) {
  return get_sign(c, fmt, packed) == c.bv_val(1, 1);
}

inline z3::expr is_positive(z3::context &c, const format &fmt, const z3::expr &packed) {
  return get_sign(c, fmt, packed) == c.bv_val(0, 1);
}

// Pack fields back into a packed float
inline z3::expr make_packed(z3::context &c, const format &fmt,
                            const z3::expr &sign,    // 1 bit
                            const z3::expr &exp,     // E bits
                            const z3::expr &sig) {   // S-1 bits
  return z3::concat(z3::concat(sign, exp), sig);
}

inline z3::expr make_zero(z3::context &c, const format &fmt, const z3::expr &sign) {
  return make_packed(c, fmt, sign, c.bv_val(0, fmt.E), c.bv_val(0, fmt.S - 1));
}

inline z3::expr make_inf(z3::context &c, const format &fmt, const z3::expr &sign) {
  bwt max_exp = (1ULL << fmt.E) - 1;
  return make_packed(c, fmt, sign, c.bv_val(max_exp, fmt.E), c.bv_val(0, fmt.S - 1));
}

inline z3::expr make_nan(z3::context &c, const format &fmt) {
  bwt max_exp = (1ULL << fmt.E) - 1;
  // Canonical NaN: positive, quiet NaN with MSB of significand set
  bwt qnan_sig = 1ULL << (fmt.S - 2);
  return make_packed(c, fmt, c.bv_val(0, 1), c.bv_val(max_exp, fmt.E), c.bv_val(qnan_sig, fmt.S - 1));
}

// ============================================================
// Negate: flip the sign bit (works for all values including NaN)
// IEEE 754 Section 5.5.1: negate(x) flips the sign bit
// ============================================================
inline z3::expr negate(z3::context &c, const format &fmt, const z3::expr &packed) {
  unsigned w = (unsigned)fmt.packed_width();
  z3::expr sign_mask = c.bv_val((uint64_t)1 << (w - 1), w);
  return packed ^ sign_mask;
}

// ============================================================
// Absolute value: clear the sign bit
// IEEE 754 Section 5.5.1: abs(x) clears the sign bit
// ============================================================
inline z3::expr abs(z3::context &c, const format &fmt, const z3::expr &packed) {
  unsigned w = (unsigned)fmt.packed_width();
  z3::expr sign_mask = z3::expr(c, Z3_mk_bvnot(c, c.bv_val((uint64_t)1 << (w - 1), w)));
  return packed & sign_mask;
}

// ============================================================
// IEEE 754 equality: +0 == -0, NaN != NaN, NaN != anything
// ============================================================
inline z3::expr ieee754_equal(z3::context &c, const format &fmt,
                              const z3::expr &a, const z3::expr &b) {
  z3::expr neither_nan = !is_nan(c, fmt, a) && !is_nan(c, fmt, b);
  z3::expr both_zero = is_zero(c, fmt, a) && is_zero(c, fmt, b);
  return neither_nan && (both_zero || (a == b));
}

// ============================================================
// IEEE 754 less-than: NaN is unordered
// ============================================================

// Helper: get the real value as a wide signed integer for comparison
// We use a representation wide enough to hold any value unambiguously.
// For comparison purposes, we convert to a signed integer representation:
//   positive numbers: +exp_unbiased * 2^(S-1) + significand (with hidden bit)
//   negative numbers: negate the above
// But this is complex. Instead, for less-than, we use the standard
// IEEE 754 comparison algorithm directly on the packed representation.
//
// IEEE 754 total ordering on non-NaN, non-zero values:
//   -inf < -normal < -subnormal < -0 = +0 < +subnormal < +normal < +inf
//
// For same-sign values, the packed representation (exponent:significand)
// is ordered the same as the magnitude, so we can compare as unsigned integers.

inline z3::expr less_than(z3::context &c, const format &fmt,
                          const z3::expr &a, const z3::expr &b) {
  z3::expr a_nan = is_nan(c, fmt, a);
  z3::expr b_nan = is_nan(c, fmt, b);
  z3::expr neither_nan = !a_nan && !b_nan;

  z3::expr a_sign = get_sign(c, fmt, a);
  z3::expr b_sign = get_sign(c, fmt, b);
  z3::expr a_neg = a_sign == c.bv_val(1, 1);
  z3::expr b_neg = b_sign == c.bv_val(1, 1);

  z3::expr a_zero = is_zero(c, fmt, a);
  z3::expr b_zero = is_zero(c, fmt, b);

  // Magnitude bits (exponent:significand without sign)
  bwt mag_w = fmt.E + fmt.S - 1;
  z3::expr a_mag = a.extract(mag_w - 1, 0);
  z3::expr b_mag = b.extract(mag_w - 1, 0);

  // Both positive: a < b iff a_mag < b_mag (unsigned)
  z3::expr both_pos = !a_neg && !b_neg;
  z3::expr pos_lt = z3::ult(a_mag, b_mag);

  // Both negative: a < b iff a_mag > b_mag (larger magnitude = more negative)
  z3::expr both_neg = a_neg && b_neg;
  z3::expr neg_lt = z3::ult(b_mag, a_mag);

  // Mixed signs: negative < positive (unless both zero)
  z3::expr mixed_lt = a_neg && !b_neg;

  // Both zero: not less than
  z3::expr both_zero = a_zero && b_zero;

  return neither_nan &&
    z3::ite(both_zero, c.bool_val(false),
    z3::ite(both_pos, pos_lt,
    z3::ite(both_neg, neg_lt,
    mixed_lt)));
}

inline z3::expr less_than_or_equal(z3::context &c, const format &fmt,
                                   const z3::expr &a, const z3::expr &b) {
  return less_than(c, fmt, a, b) || ieee754_equal(c, fmt, a, b);
}

} // namespace ieee754_ref

#endif
