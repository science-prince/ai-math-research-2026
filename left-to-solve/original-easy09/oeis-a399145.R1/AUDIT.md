# oeis-a399145.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a399145_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a399145.R1

- **Reviewer**: Independent Cross-Group Reviewer A1
- **Verdict**: PASS
- **Soundness**: Verified union decomposition, `triple_of_distinct_pairs` disjointness reduction, and `Set.ncard` finite additivity.
- **Target Exactness**: `main : H1 → H2 → type_of% @OMA.S_oeis_a399145.main` matches official statement verbatim.
- **Non-Vacuity**: `H1` (`noTriple 1`) and `H2` (pairwise count `2*(m - gcd(m,k))`) are clean, natural, independent, and non-vacuous subproblems.

```

## oeis-a399145_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a399145.R1.lean` at `reductions/oeis-a399145.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a399145.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `type_of% @OMA.S_oeis_a399145.main`.

```

## oeis-a399145_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a399145_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a399145_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a399145.R1.lean", "type": "reduction", "problem": "oeis-a399145.R1", "hypotheses": ["noTriple 1", "∀ m k : ℕ, 3 ≤ m → m < k →\n    ({p : ℂ | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}).Finite ∧\n    ({p : ℂ | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}).ncard =\n      2 * (m - m.gcd k)"], "module": "OMAReductions.R_oeis_a399145_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a399145_R1.main", "imports": "OMAStatements.S_oeis_a399145", "errors": [], "target": "type_of% @OMA.S_oeis_a399145.main", "decl": "OMA.S_oeis_a399145.main"}

```

## oeis-a399145_R1/WRITEUP.md

```
# OEIS A399145.R1 — Mathematical Writeup

## Target
`OMA.S_oeis_a399145.main`: Exact crossing count formula for the Farey/circle-chord crossing set `crossingSet 1 N`.

## Unconditional Core Result
We unconditionally prove:
1. Decomposition `crossingSet 1 N = ⋃ mk ∈ orderPairs N, pairCrossings 1 mk.1 mk.2`.
2. Pairwise disjointness of the pair-crossing sets under `noTriple 1` via `triple_of_distinct_pairs`.
3. Finite disjoint additivity `Set.ncard_biUnion_finset`, reducing the global crossing count to the sum of pairwise crossing counts over `orderPairs N`.

## Reduction Split
- `H1`: `noTriple 1` (no triple intersections among the chord family).
- `H2`: Exact pairwise crossing count `2 * (m - m.gcd k)` for each `(m, k) ∈ orderPairs N`.

```
