CXX = g++
CXXFLAGS = -std=c++17 -O2 -I../../
LDFLAGS = -lz3

PROGS = prove_all smoke_test

.PHONY: all clean

all: $(PROGS)

prove_all: prove_all.cpp z3_backend.h ieee754_reference.h proof_harness.h
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)

smoke_test: smoke_test.cpp z3_backend.h
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)

clean:
	rm -f $(PROGS)
