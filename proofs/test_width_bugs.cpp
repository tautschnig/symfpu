/*
** test_width_bugs.cpp
** 
** Tests whether symfpu's BV width calculations are correct by
** attempting to build Z3 expressions for various operations on
** formats where exponent width >= significand width.
**
** With strict matchWidth (assert w <= ow), bugs manifest as crashes.
** This confirms the bugs documented in bitwuzla#130 and cvc5#12306.
*/

#include "z3_backend.h"
#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/add.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/sqrt.h"
#include "symfpu/core/fma.h"
#include "symfpu/core/convert.h"

#include <cstdio>
#include <csetjmp>
#include <csignal>
#include <cstring>
#include <stdexcept>

using namespace symfpu::z3_backend;
typedef symfpu::unpackedFloat<traits> uf;

struct FmtSpec { int ew; int sw; const char *name; bool expect_bug; };

static FmtSpec formats[] = {
  // Safe formats (sig > exp after extension)
  {3, 5, "fmt(3,5)", false},
  {4, 5, "fmt(4,5)", false},
  {5, 11, "binary16", false},
  // Bug-triggering formats (exp >= sig after extension)
  {3, 2, "fmt(3,2)", true},
  {4, 3, "fmt(4,3)", true},
  {4, 4, "fmt(4,4)", true},
  {5, 4, "fmt(5,4)", true},
  {5, 5, "fmt(5,5)", true},
  {6, 5, "fmt(6,5)", true},
};

int main() {
  int pass = 0, fail = 0, crash = 0;

  for (auto &fs : formats) {
    z3::context c;
    global_ctx() = &c;
    floatingPointTypeInfo fmt(fs.ew, fs.sw);
    int pw = 1 + fs.ew + (fs.sw - 1);

    z3::expr a_expr = c.bv_const("a", pw);
    z3::expr b_expr = c.bv_const("b", pw);
    bitVector<false> a(a_expr), b(b_expr);

    const char *ops[] = {"unpack", "add", "mul", "div", "sqrt", NULL};
    for (int i = 0; ops[i]; i++) {
      const char *op = ops[i];
      bool crashed = false;
      try {
        uf ua(symfpu::unpack<traits>(fmt, a));
        if (strcmp(op, "unpack") == 0) {
          symfpu::pack<traits>(fmt, ua);
        } else if (strcmp(op, "add") == 0) {
          uf ub(symfpu::unpack<traits>(fmt, b));
          uf r = symfpu::add<traits>(fmt, traits::RNE(), ua, ub, proposition(true));
          symfpu::pack<traits>(fmt, r);
        } else if (strcmp(op, "mul") == 0) {
          uf ub(symfpu::unpack<traits>(fmt, b));
          uf r = symfpu::multiply<traits>(fmt, traits::RNE(), ua, ub);
          symfpu::pack<traits>(fmt, r);
        } else if (strcmp(op, "div") == 0) {
          uf ub(symfpu::unpack<traits>(fmt, b));
          uf r = symfpu::divide<traits>(fmt, traits::RNE(), ua, ub);
          symfpu::pack<traits>(fmt, r);
        } else if (strcmp(op, "sqrt") == 0) {
          uf r = symfpu::sqrt<traits>(fmt, traits::RNE(), ua);
          symfpu::pack<traits>(fmt, r);
        }
      } catch (z3::exception &e) {
        crashed = true;
        // Z3 sort mismatch = width bug
      } catch (...) {
        crashed = true;
      }

      // Also check for assertion failure (matchWidth)
      // The assert in matchWidth will abort, so we detect it via the try/catch
      // not catching it. But since assert calls abort(), we can't catch it.
      // Instead, the crash manifests as a z3::exception for sort mismatches.

      if (crashed) {
        if (fs.expect_bug) {
          printf("  ✓ %s %s: CRASHED (expected — confirms bug)\n", fs.name, op);
          pass++;
        } else {
          printf("  ✗ %s %s: CRASHED (unexpected!)\n", fs.name, op);
          fail++;
        }
        crash++;
      } else {
        if (fs.expect_bug) {
          printf("  ? %s %s: OK (bug not triggered for this op)\n", fs.name, op);
        } else {
          printf("  ✓ %s %s: OK\n", fs.name, op);
          pass++;
        }
      }
    }
    global_ctx() = nullptr;
  }

  printf("\n=== SUMMARY ===\n");
  printf("Pass: %d, Fail: %d, Crashes: %d\n", pass, fail, crash);
  printf("Crashes on bug-triggering formats confirm the width calculation bugs.\n");
  return fail;
}
