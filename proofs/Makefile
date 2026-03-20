CXX = g++
CXXFLAGS = -std=c++17 -O2 -I../../
LDFLAGS = -lz3

.PHONY: all clean verify verify-8bit verify-10bit

all: prove_all smoke_test flocq_table symfpu_table

# Z3 QF_BV proofs
prove_all: prove_all.cpp z3_backend.h ieee754_reference.h ieee754_arithmetic.h proof_harness.h
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)

smoke_test: smoke_test.cpp z3_backend.h
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)

# Flocq oracle (requires coq, libcoq-flocq, ocaml, zarith)
flocq_oracle.vo flocq_extracted.ml flocq_extracted.mli: flocq_oracle.v
	coqc flocq_oracle.v

flocq_table: flocq_extracted.mli flocq_extracted.ml flocq_table.ml
	ocamlfind ocamlopt -package zarith -linkpkg $^ -o $@

symfpu_table: symfpu_table.cpp
	$(CXX) -std=c++17 -O2 -DNDEBUG -I../../ -o $@ $< ../baseTypes/simpleExecutable.cpp

# Verification targets
verify-8bit: flocq_table symfpu_table
	./verify_against_flocq.sh 3 4

verify-10bit: flocq_table symfpu_table
	./verify_against_flocq.sh 4 5

verify: verify-8bit verify-10bit

clean:
	rm -f prove_all smoke_test flocq_table symfpu_table
	rm -f flocq_extracted.cm* flocq_table.cm*
	rm -f *.vo* *.glob .*.aux .lia.cache
