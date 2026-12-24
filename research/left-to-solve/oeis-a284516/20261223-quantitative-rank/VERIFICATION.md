# Reproduction and verified scope

From this directory, run `bash replay.sh path/to/lean` using
Lean 4.33.1, GCC with C++17 and unsigned 128-bit extension, and
Python 3 exposing Decimal.ln (3.11 or newer). Default Lean is
`../toolchain/lean-4.33.1-linux/bin/lean` relative to this directory.
The replay verifies SHA-256 hashes, builds into a fresh /tmp directory,
fails on any nonzero exit, and compares each of three logs byte for byte.
Memory use is roughly 0.5 GiB for the full graph computation.

1. Strict Lean `--stdin --threads=1 --trust=0 -DwarningAsError=true`
   checks 6 declarations. Lean proves the finite-cardinality inequality,
   abstract charging and hitting-time statements, and generic list
   decoding facts. Only standard logical axioms occur; no custom axiom,
   sorry or native_decide. It does **not** check the actual decimal
   transition graph, its radii, or the Perron–Frobenius application.
2. **Computer-assisted**, exact C++ review constructs the complete
   graph and checks every one of the ~78 million state/digit tests
   using a second edge routine, every emitted transition, state reachability,
   all graph distance/finite-path rank inequalities and their witnesses,
   exact 16-digit tag capacity, and two exact spectral ratios. All
   integer operations are bounded: state encoding < 2^50, edge indices
   < 2^28, power coordinates <= 2^52, sums < 2^56, and comparisons
   use unsigned 128-bit arithmetic.
3. Separate Python code reads no C++ graph data. It made 120,990 direct
   suffix vs countdown comparisons, enumerated 20,816,613 literal-word
   branch tests to count exactly 620 length-15 and 1,395 length-16
   tags, checked all 624 length-tag encodings, 9,984 parser examples
   and 624 representative valid long bridges. It recomputed the
   approximate exponent from the frozen ratio bounds, not the entire
   graph independently.

The infinite-word interpretation, actual bridge path construction,
application to numerical ranks, and Perron–Frobenius transfer
are the paper proof. The quantitative result does not depend on
guessing a fit from a finite sequence. Our parent independently
reviews and replays the packet before any personal archival.
