# Verification

Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), actual command in the attached approved execution environment:
```sh
lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
python3 -B replay.py
sha256sum -c SHA256SUMS
```

The Lean command exited 0 with 21 axiom audits. Every theorem reports only propext, Classical.choice and Quot.sound. The file imports Lean (no mathlib) and uses no admitted proofs, custom axioms or native_decide. Lean covers the exact rational bookkeeping theorems, not the real compactness/lower semicontinuity, finite-dimensional existence over ℝ or the infinite-dimensional recovery theorem. No official checker run was claimed.

The independent Fraction replay passed: 132 periodic spline profiles with 1,584 exact integration intervals; 288 cube sections, 1,740 actual boundary moves, 576 weighted-loss checks; 120 rational directions with 45,500 fourth-tensor entries; and 3,850 exact two-cell Jensen cases. These are finite replay families, not proofs of analytic convergence.
