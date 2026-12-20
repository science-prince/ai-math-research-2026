# Frozen checkpoint handoff

Problem: independent transversals at width 2d, Value 02 row 3. Left to Solve displayed Find a Proof, no verified full solution. No official write or verifier. Full count, the two-part total effective-mass question, unbalanced isolated degree-two parts, same-endpoint petals and dense cores are still open.

The checkpoint proves unconditional weighted local suppression of any three consecutive degree-two internal parts with distinct endpoints. The proof uses a direct row/column averaging debit, not binary or alternating rounding. Together with the two-part lemma, it removes a vertex-simple distinct-endpoint run of any length at least two at a factor of at least d per removed part. The paper also proves the stronger orientation-specific strict-slack factor g(E).

Replay from this folder:
1. `node check_triple.js` (local, no dependencies).
2. `../../../toolchain/lean-4.33.1-linux/bin/lean AveragingCore.lean` (or any Lean 4.33.1 with Std).
3. `sha256sum -c SHA256SUMS`.

The exact independent checker covered 3,946 paths, 60,868 oriented rows, 4,032 brute cross-checks, 2,274 positive deficits, 231 nonzero tight equalities and 1,771 strict positive rows with last internal arm mass different from one. It replays the prior singleton/binary/alternating counterexamples and tests 640 feasible extensions of the latter two. The arbitrary-real weighted proof is in PROGRESS.md. Lean proves the full rational row budget, compatibility reversal, and the local pointwise replacement, not the full graph-counting conjecture or the optional strict-slack multiplier. See BLOCKED.md.
