/*
** symfpu_table.cpp — Binary output of symfpu results for all operations.
** Usage: ./symfpu_table <mw> <ew> <op> [rm]
*/

#include "symfpu/baseTypes/simpleExecutable.h"
#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/add.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/sqrt.h"
#include "symfpu/core/fma.h"
#include "symfpu/core/remainder.h"
#include "symfpu/core/sign.h"
#include "symfpu/core/compare.h"
#include "symfpu/core/classify.h"
#include "symfpu/core/convert.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>

using traits = symfpu::simpleExecutable::traits;
using ubv = traits::ubv;
using prop = traits::prop;
using fpt = traits::fpt;
using rm = traits::rm;
using uf = symfpu::unpackedFloat<traits>;

static rm rm_of_int(int i) {
  switch (i) {
    case 0: return traits::RNE();
    case 1: return traits::RNA();
    case 2: return traits::RTP();
    case 3: return traits::RTN();
    case 4: return traits::RTZ();
    default: return traits::RNE();
  }
}

static void out16(uint16_t v) { fwrite(&v, 2, 1, stdout); }
static void out16s(int16_t v) { fwrite(&v, 2, 1, stdout); }

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "Usage: %s <mw> <ew> <op> [rm]\n", argv[0]); return 1; }

  int mw = atoi(argv[1]);
  int ew = atoi(argv[2]);
  const char *op = argv[3];
  int rmi = argc > 4 ? atoi(argv[4]) : -1;

  fpt fmt(ew, mw + 1);
  int pw = 1 + ew + mw;
  int N = 1 << pw;

  auto pk = [&](const uf &u) -> uint16_t { return (uint16_t)symfpu::pack<traits>(fmt, u).contents(); };
  auto up = [&](int a) -> uf { return symfpu::unpack<traits>(fmt, ubv(pw, a)); };

  if (strcmp(op, "roundtrip") == 0) {
    for (int a = 0; a < N; a++) out16(pk(up(a)));
  } else if (strcmp(op, "neg") == 0) {
    for (int a = 0; a < N; a++) out16(pk(symfpu::negate<traits>(fmt, up(a))));
  } else if (strcmp(op, "abs") == 0) {
    for (int a = 0; a < N; a++) out16(pk(symfpu::absolute<traits>(fmt, up(a))));
  } else if (strcmp(op, "sqrt") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) out16(pk(symfpu::sqrt<traits>(fmt, r, up(a))));
  } else if (strcmp(op, "rti") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) out16(pk(symfpu::roundToIntegral<traits>(fmt, r, up(a))));
  } else if (strcmp(op, "compare") == 0) {
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        // -1=Lt, 0=Eq, 1=Gt, 2=unordered
        bool is_nan_a = symfpu::isNaN<traits>(fmt, ua);
        bool is_nan_b = symfpu::isNaN<traits>(fmt, ub);
        if (is_nan_a || is_nan_b) { out16s(2); continue; }
        bool lt = symfpu::lessThan<traits>(fmt, ua, ub);
        bool eq = symfpu::ieee754Equal<traits>(fmt, ua, ub);
        if (lt) out16s(-1);
        else if (eq) out16s(0);
        else out16s(1);
      }
    }
  } else if (strcmp(op, "max") == 0) {
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        uf result = symfpu::max<traits>(fmt, ua, ub, prop(false));
        out16(pk(result));
      }
    }
  } else if (strcmp(op, "min") == 0) {
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        uf result = symfpu::min<traits>(fmt, ua, ub, prop(false));
        out16(pk(result));
      }
    }
  } else if (strcmp(op, "add") == 0 || strcmp(op, "mul") == 0 || strcmp(op, "div") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        uf result = (strcmp(op, "add") == 0) ?
          symfpu::add<traits>(fmt, r, ua, ub, prop(true)) :
          (strcmp(op, "mul") == 0) ?
          symfpu::multiply<traits>(fmt, r, ua, ub) :
          symfpu::divide<traits>(fmt, r, ua, ub);
        out16(pk(result));
      }
    }
  } else if (strcmp(op, "rem") == 0) {
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        out16(pk(symfpu::remainder<traits>(fmt, ua, ub)));
      }
    }  } else if (strcmp(op, "fma") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      for (int b = 0; b < N; b++) {
        uf ub = up(b);
        for (int c = 0; c < N; c++) {
          uf uc = up(c);
          out16(pk(symfpu::fma<traits>(fmt, r, ua, ub, uc)));
        }
      }
    }
  } else if (strcmp(op, "f2f_widen") == 0) {
    // Convert to wider format (ew+1, sw*2) and back — tests convertFloatToFloat roundtrip
    rm r = rm_of_int(rmi);
    fpt wide(ew + 1, (mw + 1) * 2);
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      uf widened = symfpu::convertFloatToFloat<traits>(fmt, wide, r, ua);
      uf narrowed = symfpu::convertFloatToFloat<traits>(wide, fmt, r, widened);
      out16(pk(narrowed));
    }
  } else if (strcmp(op, "ubv2f") == 0) {
    // Convert unsigned BV to float and back
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      ubv input(pw, a);
      uf converted = symfpu::convertUBVToFloat<traits>(fmt, r, input);
      out16(pk(converted));
    }
  } else if (strcmp(op, "f2ubv") == 0) {
    // Convert float to unsigned BV
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      ubv result = symfpu::convertFloatToUBV<traits>(fmt, r, ua, pw, ubv(pw, 0));
      out16((uint16_t)result.contents());
    }
  } else if (strcmp(op, "sbv2f") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      int64_t sv = (a < (1 << (pw-1))) ? (int64_t)a : (int64_t)a - (1 << pw);
      traits::sbv input(pw, sv);
      uf converted = symfpu::convertSBVToFloat<traits>(fmt, r, input);
      out16(pk(converted));
    }
  } else if (strcmp(op, "f2sbv") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < N; a++) {
      uf ua = up(a);
      traits::sbv result = symfpu::convertFloatToSBV<traits>(fmt, r, ua, pw, traits::sbv(pw, 0));
      int64_t sv = result.contents();
      uint16_t uv = (uint16_t)(sv < 0 ? sv + (1 << pw) : sv);
      out16(uv);
    }
  } else {
    fprintf(stderr, "Unknown op: %s\n", op);
    return 1;
  }
  return 0;
}
