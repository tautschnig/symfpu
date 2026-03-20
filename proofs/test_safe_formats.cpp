#include "z3_backend.h"
#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/add.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/sqrt.h"
#include <cstdio>
#include <stdexcept>
#include <cstring>
using namespace symfpu::z3_backend;
typedef symfpu::unpackedFloat<traits> uf;

int main() {
  printf("Testing which formats have no width bugs in symbolic encoding:\n\n");
  for (int ew = 2; ew <= 8; ew++) {
    for (int sw = 2; sw <= 24; sw++) {
      z3::context c;
      global_ctx() = &c;
      floatingPointTypeInfo fmt(ew, sw);
      int pw = 1 + ew + (sw - 1);
      z3::expr ae = c.bv_const("a", pw);
      z3::expr be = c.bv_const("b", pw);
      bitVector<false> a(ae), b(be);
      const char *ops[] = {"add", "mul", "div", "sqrt", NULL};
      bool any_bug = false;
      for (int i = 0; ops[i]; i++) {
        try {
          uf ua(symfpu::unpack<traits>(fmt, a));
          uf ub(symfpu::unpack<traits>(fmt, b));
          if (strcmp(ops[i], "add") == 0) {
            uf r = symfpu::add<traits>(fmt, traits::RNE(), ua, ub, proposition(true));
            symfpu::pack<traits>(fmt, r);
          } else if (strcmp(ops[i], "mul") == 0) {
            uf r = symfpu::multiply<traits>(fmt, traits::RNE(), ua, ub);
            symfpu::pack<traits>(fmt, r);
          } else if (strcmp(ops[i], "div") == 0) {
            uf r = symfpu::divide<traits>(fmt, traits::RNE(), ua, ub);
            symfpu::pack<traits>(fmt, r);
          } else if (strcmp(ops[i], "sqrt") == 0) {
            uf r = symfpu::sqrt<traits>(fmt, traits::RNE(), ua);
            symfpu::pack<traits>(fmt, r);
          }
        } catch (...) { any_bug = true; break; }
      }
      if (!any_bug) printf("  ✓ fmt(%d,%d)\n", ew, sw);
      global_ctx() = nullptr;
    }
  }
}
