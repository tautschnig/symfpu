/*
** proof_harness.h
**
** Framework for proving symfpu operations correct against
** an independent IEEE 754 reference, using Z3 QF_BV.
*/

#ifndef PROOF_HARNESS_H
#define PROOF_HARNESS_H

#include <z3++.h>
#include <cstdio>
#include <cstdint>
#include <string>
#include <vector>

#include "z3_backend.h"
#include "ieee754_reference.h"

#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/sign.h"
#include "symfpu/core/classify.h"
#include "symfpu/core/compare.h"
#include "symfpu/core/add.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/sqrt.h"
#include "symfpu/core/fma.h"
#include "symfpu/core/remainder.h"
#include "symfpu/core/convert.h"

namespace proof {

using traits = symfpu::z3_backend::traits;
using ubv = traits::ubv;
using sbv = traits::sbv;
using prop = traits::prop;
using fpt = traits::fpt;
using rm = traits::rm;
using uf = symfpu::unpackedFloat<traits>;

struct ProofResult {
  std::string name;
  bool proved;
  std::string counterexample; // empty if proved
};

// Helper: create a symbolic packed float
inline ubv symbolic_packed(z3::context &c, const fpt &fmt, const std::string &name) {
  return ubv(c.bv_const(name.c_str(), fmt.packedWidth()));
}

// Helper: create a symbolic rounding mode (3-bit BV, values 0-4)
inline rm symbolic_rm(z3::context &c, const std::string &name) {
  z3::expr r = c.bv_const(name.c_str(), 3);
  return rm(r);
}

// Helper: constrain rounding mode to valid values
inline void constrain_rm(z3::solver &s, const rm &r) {
  s.add(z3::ule(r.getExpr(), r.getExpr().ctx().bv_val(4, 3)));
}

// Helper: unpack, apply symfpu op, repack
inline ubv symfpu_roundtrip(const fpt &fmt, const ubv &packed) {
  uf unpacked(symfpu::unpack<traits>(fmt, packed));
  return symfpu::pack<traits>(fmt, unpacked);
}

// Helper: check if a packed value is NaN
inline z3::expr packed_is_nan(z3::context &c, const fpt &fmt, const z3::expr &packed) {
  ieee754_ref::format rfmt{fmt.exponentWidth(), fmt.significandWidth()};
  return ieee754_ref::is_nan(c, rfmt, packed);
}

// Core proof function: prove that (assumption => conclusion) is valid
// Returns true if proved (UNSAT for negation)
inline ProofResult prove(z3::context &c, const std::string &name,
                         const z3::expr &assumption,
                         const z3::expr &conclusion) {
  z3::solver s(c);
  s.set("timeout", 300000u); // 5 minute timeout
  s.add(assumption);
  s.add(!conclusion);

  ProofResult pr;
  pr.name = name;

  try {
    auto result = s.check();

    if (result == z3::unsat) {
      pr.proved = true;
      printf("  ✓ PROVED: %s\n", name.c_str());
    } else if (result == z3::sat) {
      pr.proved = false;
      auto m = s.get_model();
      pr.counterexample = "SAT model found";
      printf("  ✗ COUNTEREXAMPLE for %s:\n", name.c_str());
      for (unsigned i = 0; i < m.size(); i++) {
        z3::func_decl v = m[i];
        printf("    %s = %s\n", v.name().str().c_str(),
               m.get_const_interp(v).to_string().c_str());
      }
    } else {
      pr.proved = false;
      pr.counterexample = "UNKNOWN/TIMEOUT";
      printf("  ? UNKNOWN: %s\n", name.c_str());
    }
  } catch (z3::exception &e) {
    pr.proved = false;
    pr.counterexample = std::string("Z3 ERROR: ") + e.msg();
    printf("  ✗ Z3 ERROR in %s: %s\n", name.c_str(), e.msg());
  }
  return pr;
}

// Simpler: prove conclusion is valid (no assumption)
inline ProofResult prove(z3::context &c, const std::string &name,
                         const z3::expr &conclusion) {
  return prove(c, name, c.bool_val(true), conclusion);
}

} // namespace proof

#endif
