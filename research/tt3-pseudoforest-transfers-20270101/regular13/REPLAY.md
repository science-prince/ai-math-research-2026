# Reproduce the exact regular-13 stage

The [primary McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/rt13.txt.gz)
is stored as rt13.mckay.txt.gz. Its SHA-256 value is in REGENERATED_SHA256SUMS.txt.
The complete binary lower-witness streams are generated locally rather than
included as large repository objects; every actual full-run log, hard-patch
record, exact dual and generator source is archived.

1. Run python3 count_regular_burnside.py (no numerical library).
2. Run bash replay_exact.sh with the verified local catalogue. It compiles the
   main C++ finder and independent C++20 verifier, regenerates the bounded
   initial witness file, applies the 11 literal patches, and runs both
   independent lower/upper verifiers. It uses around 160 MB transient disk
   for two regenerated streams; it needs no SciPy or SAT solver.
3. Run python3 verify_balancing_family.py for the constructive check.
4. Optionally regenerate the half-integer dual LP suggestions using
   OPENBLAS_NUM_THREADS=1 python3 make_exact_upper.py (SciPy). This is not
   needed for the exact proof. The exact verifier separately proves every
   exported upper weight bound, without trusting the numerical optimizer.
5. Optional hard replays: compile close_24.cc and pipe the latest field of
   the NO25 line in hard-initial.txt into it. For the other ten rows, pipe
   each last field to pack_regular13 0 1 240000 an-output-file.witness.
   The archived hard raw receipts and exact lower-witness patch can be
   decoded independently. The no-full statuses themselves are not used as
   upper bounds; every upper bound has a rational or parity certificate.

The catalogue plus Burnside and exact canonical distinctness verify
exhaustiveness; no undocumented catalogue ordering or file count is assumed.
The timing footer differs between machines. SHA-256 below applies to
deterministic binaries and regenerated witnesses, not timing footers.
