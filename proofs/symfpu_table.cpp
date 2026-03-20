/*
** symfpu_table.cpp — Fast binary output of symfpu results.
** Binary format: sequence of 16-bit LE values.
** Usage: ./symfpu_table <mw> <ew> <op> [rm]
*/

#include "symfpu/baseTypes/simpleExecutable.h"
#include "symfpu/core/unpackedFloat.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/add.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/sqrt.h"
#include "symfpu/core/sign.h"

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

static void out_val(uint16_t v) {
  fwrite(&v, 2, 1, stdout);
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "Usage: %s <mw> <ew> <op> [rm]\n", argv[0]); return 1; }

  int mw = atoi(argv[1]);
  int ew = atoi(argv[2]);
  const char *op = argv[3];
  int rmi = argc > 4 ? atoi(argv[4]) : -1;

  fpt fmt(ew, mw + 1);
  int packed_width = 1 + ew + mw;
  int num_values = 1 << packed_width;

  if (strcmp(op, "roundtrip") == 0) {
    for (int a = 0; a < num_values; a++)
      out_val((uint16_t)symfpu::pack<traits>(fmt, symfpu::unpack<traits>(fmt, ubv(packed_width, a))).contents());
  } else if (strcmp(op, "neg") == 0) {
    for (int a = 0; a < num_values; a++) {
      uf ua(symfpu::unpack<traits>(fmt, ubv(packed_width, a)));
      out_val((uint16_t)symfpu::pack<traits>(fmt, symfpu::negate<traits>(fmt, ua)).contents());
    }
  } else if (strcmp(op, "abs") == 0) {
    for (int a = 0; a < num_values; a++) {
      uf ua(symfpu::unpack<traits>(fmt, ubv(packed_width, a)));
      out_val((uint16_t)symfpu::pack<traits>(fmt, symfpu::absolute<traits>(fmt, ua)).contents());
    }
  } else if (strcmp(op, "sqrt") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < num_values; a++) {
      uf ua(symfpu::unpack<traits>(fmt, ubv(packed_width, a)));
      out_val((uint16_t)symfpu::pack<traits>(fmt, symfpu::sqrt<traits>(fmt, r, ua)).contents());
    }
  } else if (strcmp(op, "add") == 0 || strcmp(op, "mul") == 0 || strcmp(op, "div") == 0) {
    rm r = rm_of_int(rmi);
    for (int a = 0; a < num_values; a++) {
      if (a % 1000 == 0)
        fprintf(stderr, "\r%s rm=%d: %d/%d (%.1f%%)", op, rmi, a, num_values,
                100.0 * a / num_values);
      uf ua(symfpu::unpack<traits>(fmt, ubv(packed_width, a)));
      for (int b = 0; b < num_values; b++) {
        uf ub(symfpu::unpack<traits>(fmt, ubv(packed_width, b)));
        uf result = (strcmp(op, "add") == 0) ?
          symfpu::add<traits>(fmt, r, ua, ub, prop(true)) :
          (strcmp(op, "mul") == 0) ?
          symfpu::multiply<traits>(fmt, r, ua, ub) :
          symfpu::divide<traits>(fmt, r, ua, ub);
        out_val((uint16_t)symfpu::pack<traits>(fmt, result).contents());
      }
    }
    fprintf(stderr, "\r%s rm=%d: done                    \n", op, rmi);
  } else {
    fprintf(stderr, "Unknown op: %s\n", op);
    return 1;
  }
  return 0;
}
