/*
** smoke_test.cpp
** Quick compilation test for the Z3 backend.
*/
#include "z3_backend.h"
#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"

using namespace symfpu::z3_backend;

int main() {
  z3::context c;
  global_ctx() = &c;

  // Smallest valid format: 2-bit exponent, 4-bit significand (including hidden bit)
  // Total packed width = 1 (sign) + 2 (exp) + 3 (sig) = 6 bits
  floatingPointTypeInfo fmt(2, 4);

  // Create a symbolic 6-bit input
  z3::expr input = c.bv_const("x", 6);
  bitVector<false> packed(input);

  // Unpack it
  auto unpacked = symfpu::unpack<traits>(fmt, packed);

  // Pack it back
  auto repacked = symfpu::pack<traits>(fmt, unpacked);

  // Prove roundtrip: pack(unpack(x)) == x for all valid packed floats
  // (NaN payload may differ, so we need to handle that)
  z3::solver s(c);
  s.add(repacked.getExpr() != input);

  // Exclude NaN inputs (multiple NaN encodings map to one canonical NaN)
  // For fmt(2,4): packed = [sign:1][exp:2][sig:3]
  // NaN: exponent all 1s, significand != 0
  z3::expr exp_bits = input.extract(4, 3);
  z3::expr sig_bits = input.extract(2, 0);
  z3::expr is_nan = (exp_bits == c.bv_val(3, 2)) && (sig_bits != c.bv_val(0, 3));
  s.add(!is_nan);

  auto result = s.check();
  if (result == z3::unsat) {
    printf("PROVED: pack(unpack(x)) == x for all non-NaN float6(3,3)\n");
  } else {
    printf("COUNTEREXAMPLE found:\n");
    auto m = s.get_model();
    printf("  x = %s\n", m.eval(input).to_string().c_str());
    printf("  pack(unpack(x)) = %s\n", m.eval(repacked.getExpr()).to_string().c_str());
  }

  global_ctx() = nullptr;
  return 0;
}
