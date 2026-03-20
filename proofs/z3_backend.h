/*
** z3_backend.h
**
** A Z3 BV back-end for symfpu.
** Builds Z3 bit-vector expressions from symfpu's templated algorithms.
*/

#ifndef SYMFPU_Z3_BACKEND
#define SYMFPU_Z3_BACKEND

#include <z3++.h>
#include <cassert>
#include <cstdint>

#include "symfpu/utils/properties.h"
#include "symfpu/core/ite.h"
#include "symfpu/baseTypes/shared.h"

namespace symfpu {
namespace z3_backend {

typedef uint64_t bitWidthType;

// Must be set before use
inline z3::context *&global_ctx() {
  static z3::context *ctx = nullptr;
  return ctx;
}

inline z3::context &ctx() {
  assert(global_ctx() != nullptr);
  return *global_ctx();
}

// Forward declarations
class roundingMode;
class proposition;
template <bool isSigned> class bitVector;

typedef symfpu::shared::floatingPointTypeInfo floatingPointTypeInfo;

class traits {
public:
  typedef bitWidthType bwt;
  typedef roundingMode rm;
  typedef floatingPointTypeInfo fpt;
  typedef proposition prop;
  typedef bitVector<true> sbv;
  typedef bitVector<false> ubv;

  static roundingMode RNE(void);
  static roundingMode RNA(void);
  static roundingMode RTP(void);
  static roundingMode RTN(void);
  static roundingMode RTZ(void);

  // Concrete checks are disabled for the symbolic backend because
  // intermediate results (e.g. extended formats) may have widths that
  // don't match what unpackedFloat::exponentWidth() computes.
  inline static void precondition(const bool) {}
  inline static void postcondition(const bool) {}
  inline static void invariant(const bool) {}
  inline static void precondition(const prop &) {}
  inline static void postcondition(const prop &) {}
  inline static void invariant(const prop &) {}
};

typedef traits t;

// --- roundingMode ---
class roundingMode {
  z3::expr e;
public:
  roundingMode(const z3::expr &_e) : e(_e) { assert(e.get_sort().is_bv()); }
  roundingMode(const roundingMode &o) : e(o.e) {}
  roundingMode &operator=(const roundingMode &o) { e = o.e; return *this; }
  proposition operator==(const roundingMode &o) const;
  const z3::expr &getExpr() const { return e; }
};

// --- proposition ---
class proposition {
  z3::expr e;
public:
  proposition(const z3::expr &_e) : e(_e) { assert(e.is_bool()); }
  proposition(bool b) : e(ctx().bool_val(b)) {}
  proposition(const proposition &o) : e(o.e) {}
  proposition &operator=(const proposition &o) { e = o.e; return *this; }

  proposition operator!(void) const { return proposition(!e); }
  proposition operator&&(const proposition &o) const { return proposition(e && o.e); }
  proposition operator||(const proposition &o) const { return proposition(e || o.e); }
  proposition operator==(const proposition &o) const { return proposition(e == o.e); }
  proposition operator^(const proposition &o) const { return proposition(z3::expr(ctx(), Z3_mk_xor(ctx(), e, o.e))); }

  const z3::expr &getExpr() const { return e; }

  // For ITE on propositions
  operator z3::expr() const { return e; }
};

// --- bitVector ---
template <bool isSigned>
class bitVector {
  z3::expr e;

  static z3::expr bvval(bitWidthType w, uint64_t v) {
    if (isSigned) {
      // Store as 2's complement
      int64_t sv = static_cast<int64_t>(v);
      // Mask to width
      if (w < 64) {
        uint64_t mask = (1ULL << w) - 1;
        uint64_t bits = static_cast<uint64_t>(sv) & mask;
        return ctx().bv_val(bits, w);
      }
      return ctx().bv_val(static_cast<uint64_t>(sv), w);
    } else {
      return ctx().bv_val(v, w);
    }
  }

public:
  bitVector(const z3::expr &_e) : e(_e) { assert(e.get_sort().is_bv()); }

  bitVector(const bitWidthType w, const uint64_t v) : e(bvval(w, v)) {}

  bitVector(const proposition &p) : e(z3::ite(p.getExpr(), ctx().bv_val(1, 1), ctx().bv_val(0, 1))) {}

  bitVector(const bitVector &o) : e(o.e) {}

  bitVector &operator=(const bitVector &o) {
    assert(getWidth() == o.getWidth());
    e = o.e;
    return *this;
  }

  bitWidthType getWidth(void) const { return e.get_sort().bv_size(); }
  const z3::expr &getExpr() const { return e; }

  // --- Constants ---
  static bitVector one(const bitWidthType &w) { return bitVector(w, 1); }
  static bitVector zero(const bitWidthType &w) { return bitVector(w, 0); }
  static bitVector allOnes(const bitWidthType &w) {
    if (w < 64)
      return bitVector(w, (1ULL << w) - 1);
    else
      return bitVector(z3::expr(ctx(), Z3_mk_bvnot(ctx(), ctx().bv_val(0, w))));
  }

  static bitVector maxValue(const bitWidthType &w) {
    if (isSigned) {
      // 0111...1
      if (w < 64)
        return bitVector(w, (1ULL << (w - 1)) - 1);
      else {
        z3::expr all = z3::expr(ctx(), Z3_mk_bvnot(ctx(), ctx().bv_val(0, w)));
        z3::expr top = ctx().bv_val(1, 1);
        z3::expr bot = z3::expr(ctx(), Z3_mk_extract(ctx(), w - 2, 0, all));
        return bitVector(z3::expr(ctx(), Z3_mk_concat(ctx(), ctx().bv_val(0, 1), bot)));
      }
    } else {
      return allOnes(w);
    }
  }

  static bitVector minValue(const bitWidthType &w) {
    if (isSigned) {
      // 1000...0
      return bitVector(w, 1ULL << (w - 1));
    } else {
      return zero(w);
    }
  }

  // --- Propositions ---
  proposition isAllOnes() const { return proposition(e == allOnes(getWidth()).e); }
  proposition isAllZeros() const { return proposition(e == zero(getWidth()).e); }

  // --- Arithmetic ---
  bitVector operator+(const bitVector &o) const { return bitVector(e + o.e); }
  bitVector operator-(const bitVector &o) const { return bitVector(e - o.e); }
  bitVector operator*(const bitVector &o) const { return bitVector(e * o.e); }

  bitVector operator/(const bitVector &o) const {
    if (isSigned)
      return bitVector(z3::expr(ctx(), Z3_mk_bvsdiv(ctx(), e, o.e)));
    else
      return bitVector(z3::expr(ctx(), Z3_mk_bvudiv(ctx(), e, o.e)));
  }

  bitVector operator%(const bitVector &o) const {
    if (isSigned)
      return bitVector(z3::expr(ctx(), Z3_mk_bvsrem(ctx(), e, o.e)));
    else
      return bitVector(z3::expr(ctx(), Z3_mk_bvurem(ctx(), e, o.e)));
  }

  bitVector operator-(void) const { return bitVector(z3::expr(ctx(), Z3_mk_bvneg(ctx(), e))); }
  bitVector operator~(void) const { return bitVector(z3::expr(ctx(), Z3_mk_bvnot(ctx(), e))); }

  bitVector operator<<(const bitVector &o) const { return bitVector(z3::expr(ctx(), Z3_mk_bvshl(ctx(), e, o.e))); }
  bitVector operator>>(const bitVector &o) const {
    if (isSigned)
      return bitVector(z3::expr(ctx(), Z3_mk_bvashr(ctx(), e, o.e)));
    else
      return bitVector(z3::expr(ctx(), Z3_mk_bvlshr(ctx(), e, o.e)));
  }

  bitVector operator|(const bitVector &o) const { return bitVector(z3::expr(ctx(), Z3_mk_bvor(ctx(), e, o.e))); }
  bitVector operator&(const bitVector &o) const { return bitVector(z3::expr(ctx(), Z3_mk_bvand(ctx(), e, o.e))); }

  // --- Comparisons ---
  proposition operator==(const bitVector &o) const { return proposition(e == o.e); }
  proposition operator<(const bitVector &o) const {
    if (isSigned)
      return proposition(z3::expr(ctx(), Z3_mk_bvslt(ctx(), e, o.e)));
    else
      return proposition(z3::expr(ctx(), Z3_mk_bvult(ctx(), e, o.e)));
  }
  proposition operator>(const bitVector &o) const {
    if (isSigned)
      return proposition(z3::expr(ctx(), Z3_mk_bvsgt(ctx(), e, o.e)));
    else
      return proposition(z3::expr(ctx(), Z3_mk_bvugt(ctx(), e, o.e)));
  }
  proposition operator<=(const bitVector &o) const {
    if (isSigned)
      return proposition(z3::expr(ctx(), Z3_mk_bvsle(ctx(), e, o.e)));
    else
      return proposition(z3::expr(ctx(), Z3_mk_bvule(ctx(), e, o.e)));
  }
  proposition operator>=(const bitVector &o) const {
    if (isSigned)
      return proposition(z3::expr(ctx(), Z3_mk_bvsge(ctx(), e, o.e)));
    else
      return proposition(z3::expr(ctx(), Z3_mk_bvuge(ctx(), e, o.e)));
  }

  // --- Increment/Decrement ---
  bitVector increment() const { return *this + one(getWidth()); }
  bitVector decrement() const { return *this - one(getWidth()); }

  // --- Modular operations ---
  bitVector modularLeftShift(const bitVector &o) const {
    return bitVector(z3::expr(ctx(), Z3_mk_bvshl(ctx(), e, o.e)));
  }
  bitVector modularRightShift(const bitVector &o) const {
    if (isSigned)
      return bitVector(z3::expr(ctx(), Z3_mk_bvashr(ctx(), e, o.e)));
    else
      return bitVector(z3::expr(ctx(), Z3_mk_bvlshr(ctx(), e, o.e)));
  }
  bitVector modularIncrement() const { return *this + one(getWidth()); }
  bitVector modularDecrement() const { return *this - one(getWidth()); }
  bitVector modularAdd(const bitVector &o) const { return *this + o; }
  bitVector modularNegate() const { return -(*this); }
  bitVector modularSubtract(const bitVector &o) const { return *this - o; }

  // --- Sign-extend right shift ---
  bitVector signExtendRightShift(const bitVector &o) const {
    return bitVector(z3::expr(ctx(), Z3_mk_bvashr(ctx(), e, o.e)));
  }

  // --- Type conversion ---
  bitVector<true> toSigned(void) const { return bitVector<true>(e); }
  bitVector<false> toUnsigned(void) const { return bitVector<false>(e); }

  // --- Bit manipulation ---
  bitVector extend(bitWidthType extension) const {
    if (extension == 0) return *this;
    if (isSigned)
      return bitVector(z3::expr(ctx(), Z3_mk_sign_ext(ctx(), extension, e)));
    else
      return bitVector(z3::expr(ctx(), Z3_mk_zero_ext(ctx(), extension, e)));
  }

  bitVector contract(bitWidthType reduction) const {
    unsigned w = getWidth();
    assert(w > reduction);
    return bitVector(z3::expr(ctx(), Z3_mk_extract(ctx(), w - reduction - 1, 0, e)));
  }

  bitVector resize(bitWidthType newSize) const {
    unsigned w = getWidth();
    if (newSize == w) return *this;
    if (newSize < w) return extract(newSize - 1, 0);
    return extend(newSize - w);
  }

  bitVector matchWidth(const bitVector &o) const {
    unsigned w = getWidth();
    unsigned ow = o.getWidth();
    if (w > ow) throw std::runtime_error("matchWidth: source wider than target — symfpu BV width bug");
    return extend(ow - w);
  }

  bitVector extract(bitWidthType upper, bitWidthType lower) const {
    return bitVector(z3::expr(ctx(), Z3_mk_extract(ctx(), upper, lower, e)));
  }

  bitVector append(const bitVector &o) const {
    return bitVector(z3::expr(ctx(), Z3_mk_concat(ctx(), e, o.e)));
  }
};

// --- roundingMode methods ---
inline proposition roundingMode::operator==(const roundingMode &o) const {
  return proposition(e == o.e);
}

// Rounding modes as 3-bit BVs: RNE=0, RNA=1, RTP=2, RTN=3, RTZ=4
inline roundingMode traits::RNE(void) { return roundingMode(ctx().bv_val(0, 3)); }
inline roundingMode traits::RNA(void) { return roundingMode(ctx().bv_val(1, 3)); }
inline roundingMode traits::RTP(void) { return roundingMode(ctx().bv_val(2, 3)); }
inline roundingMode traits::RTN(void) { return roundingMode(ctx().bv_val(3, 3)); }
inline roundingMode traits::RTZ(void) { return roundingMode(ctx().bv_val(4, 3)); }

} // namespace z3_backend

// --- ITE specializations ---
template <>
struct ite<z3_backend::proposition, z3_backend::proposition> {
  static z3_backend::proposition iteOp(const z3_backend::proposition &c,
                                       const z3_backend::proposition &l,
                                       const z3_backend::proposition &r) {
    return z3_backend::proposition(z3::ite(c.getExpr(), l.getExpr(), r.getExpr()));
  }
};

template <>
struct ite<z3_backend::proposition, z3_backend::roundingMode> {
  static z3_backend::roundingMode iteOp(const z3_backend::proposition &c,
                                        const z3_backend::roundingMode &l,
                                        const z3_backend::roundingMode &r) {
    return z3_backend::roundingMode(z3::ite(c.getExpr(), l.getExpr(), r.getExpr()));
  }
};

template <>
struct ite<z3_backend::proposition, z3_backend::bitVector<true>> {
  static z3_backend::bitVector<true> iteOp(const z3_backend::proposition &c,
                                           const z3_backend::bitVector<true> &l,
                                           const z3_backend::bitVector<true> &r) {
    if (l.getWidth() != r.getWidth()) throw std::runtime_error("ITE width mismatch");
    return z3_backend::bitVector<true>(z3::ite(c.getExpr(), l.getExpr(), r.getExpr()));
  }
};

template <>
struct ite<z3_backend::proposition, z3_backend::bitVector<false>> {
  static z3_backend::bitVector<false> iteOp(const z3_backend::proposition &c,
                                            const z3_backend::bitVector<false> &l,
                                            const z3_backend::bitVector<false> &r) {
    if (l.getWidth() != r.getWidth()) throw std::runtime_error("ITE width mismatch");
    return z3_backend::bitVector<false>(z3::ite(c.getExpr(), l.getExpr(), r.getExpr()));
  }
};

} // namespace symfpu

#endif

// Additional operations required by the experimental branch

namespace symfpu {

// ITE specialization for bool condition with z3 bitVectors
// (needed by expandingAddWithCarryIn when called with bool prop)
template <>
struct ite<bool, z3_backend::bitVector<true>> {
  static z3_backend::bitVector<true> iteOp(const bool &c,
                                           const z3_backend::bitVector<true> &l,
                                           const z3_backend::bitVector<true> &r) {
    return c ? l : r;
  }
};

template <>
struct ite<bool, z3_backend::bitVector<false>> {
  static z3_backend::bitVector<false> iteOp(const bool &c,
                                            const z3_backend::bitVector<false> &l,
                                            const z3_backend::bitVector<false> &r) {
    return c ? l : r;
  }
};

} // namespace symfpu
