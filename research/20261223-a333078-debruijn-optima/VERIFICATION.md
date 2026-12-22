# Verification

Run bash replay.sh with the absolute path to Lean 4.33.1 (release
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). The wrapper checks
the manifest, runs Lean on stdin in one thread with trust 0 and
warning-as-error, audits axioms, then runs standard-library Python
in isolation and compares both results to the exact frozen logs.

The actual Lean invocation completed 32 audit statements with only
propext, Classical.choice, Quot.sound or no axioms. It checks
finite-list capacity and deficit propagation, exact cycle tie count,
XOR inverse and same-fibre alternating arithmetic, and the tiny
direct optimum/number computations for orders 1, 2 and 3. The larger
census uses the written all-order reductions and two independent
exact programs. It is not verified by the stock checker or by Lean
at orders 7–10.

Both larger routes use exact integer bitsets, no numerical solver
or randomized heuristics. The first enumerates compatible local
necklace patterns with arc support and multiway branches, including
upper-word complement constraints for even orders. The second
enumerates literal cyclic combinations and splits on the membership
of a single vertex, with forced-membership pruning; at even orders it
works on the actual lower-order base graph projected groups. Their
counts and all odd defect-pair subtotals agree. An unrestricted
inclusion/exclusion optimizer through order 6 independently matches
all published OEIS terms. The exhausted finite ranges and statistics
are printed in REPLAY.log. Results are for labelled sets and do not
claim a solution of the separate count sequence at all orders.
