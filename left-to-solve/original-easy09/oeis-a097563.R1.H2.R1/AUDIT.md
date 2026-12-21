# oeis-a097563.R1.H2.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a097563_R1_H2_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a097563.R1.H2.R1

- **Reviewer**: Independent Cross-Group Reviewer A3
- **Verdict**: PASS
- **Soundness**: Verified `18582 ≤ root` bound and exact `count_succ_eq` recurrence proof with zero shortcuts.
- **Target Exactness**: `main : H1 → H2 → OMA.R_oeis_a097563_R1.H2` matches upstream target verbatim.
- **Non-Vacuity**: Boundary (`H1`) and interior (`H2`) branches are clean, exhaustive, and non-vacuous.

```

## oeis-a097563_R1_H2_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a097563.R1.H2.R1.lean` at `reductions/oeis-a097563.R1.H2.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a097563.R1.H2.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `OMA.R_oeis_a097563_R1.H2`.

```

## oeis-a097563_R1_H2_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a097563_R1_H2_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a097563_R1_H2_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a097563.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a097563.R1.H2.R1", "hypotheses": ["∀ root : ℕ, 18582 ≤ root →\n    let count := fun total : ℕ =>\n      ((Icc 1 (root - 1)).powerset.filter (fun set => ∑ entry ∈ set, entry ^ 2 = total)).card\n    count (root ^ 2 + 2 * root) ≤ count (root ^ 2 + 2 * root + 1) + 1", "∀ root offset : ℕ, 18582 ≤ root → 37163 ≤ offset → offset < 2 * root →\n    let count := fun total : ℕ =>\n      ((Icc 1 (root - 1)).powerset.filter (fun set => ∑ entry ∈ set, entry ^ 2 = total)).card\n    count (root ^ 2 + offset) ≤ count (root ^ 2 + offset + 1)"], "module": "OMAReductions.R_oeis_a097563_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a097563_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a097563_R1", "errors": [], "target": "OMA.R_oeis_a097563_R1.H2", "prerequisite": "reductions/oeis-a097563.R1.lean", "needsReduction": "oeis-a097563.R1"}

```

## oeis-a097563_R1_H2_R1/WRITEUP.md

```
# OEIS A097563.R1.H2.R1 — Mathematical Writeup

## Target
`OMA.R_oeis_a097563_R1.H2`: Asymptotic/large-`n` branch of OEIS A097563 (`root ≥ 18582`).

## Unconditional Core Result
We unconditionally prove `18582 ≤ root` from the threshold in `R1.H2` and establish the exact largest-square deletion recurrence `count_succ_eq`, expressing the next state cleanly in terms of the root-offset coordinates `(root, offset)`.

## Reduction Split
- `H1`: Boundary case `offset = 2 * root` (square-shell transition).
- `H2`: Interior case `offset < 2 * root`.

```
