# Reproduction

1. From this packet run `sha256sum -c SHA256SUMS`.
2. Use Lean 4.33.1 release, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6:
   `lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean`.
   Exit 0 was observed; the exact output is LEAN.log, with 38 named checks and only propext, Classical.choice, Quot.sound or no axioms. No Mathlib is required. No sorry, native_decide or added axioms.
3. Run `python3 -I -B replay.py`. Exit 0 was observed; expected stdout is REPLAY.log. It checks interval construction against explicit three-colour words, two independent closed-family traversals and brute subsets through n=3, direct tuple triples on chains through n=3, and the explicit sharpness witness to n=300. All checks are exact integer computations. The asymptotic universe of chains and the proof of the sharp level cutoff are addressed analytically in PROOF.md, not inferred from the replay.

The child executor was read-only, so the actual Lean verification used stdin without creating auxiliary files. The final packet was persisted and checked for byte-for-byte readback.
