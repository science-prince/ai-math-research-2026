# oeis-a362373.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a362373_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a362373.R1

- **Reviewer**: Independent Cross-Group Reviewer A4 (Re-Audit after vacuity fix)
- **Verdict**: PASS
- **Target Exactness**: `main : H1 → H2 → type_of% @OMA.S_oeis_a362373.main` matches official statement verbatim.
- **Non-Vacuity**: Replaced prior vacuous antecedent with clean, non-vacuous parity-split surjectivity branches `H1` (`8 ≤ k`, `Even k`) and `H2` (`5 ≤ k`, `Odd k`).
- **Soundness**: Verified `step_up`, `unbounded_of_IsA362373`, and exact initial values `f 0..f 6 = 0, 1, 3, 2, 6, 11, 4` discharging `k ∈ {0, 1, 2, 3, 4, 6}` unconditionally.
- **Hygiene**: Zero `sorry`, custom axioms, or `native_decide`.

```

## oeis-a362373_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a362373.R1.lean` at `reductions/oeis-a362373.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a362373.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `type_of% @OMA.S_oeis_a362373.main`.

```

## oeis-a362373_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a362373_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a362373_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a362373.R1.lean", "type": "reduction", "problem": "oeis-a362373.R1", "hypotheses": ["∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 8 ≤ k → Even k → ∃ n : ℕ, f n = k", "∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 5 ≤ k → Odd k → ∃ n : ℕ, f n = k"], "module": "OMAReductions.R_oeis_a362373_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a362373_R1.main", "imports": "OMAStatements.S_oeis_a362373", "errors": [], "target": "type_of% @OMA.S_oeis_a362373.main", "decl": "OMA.S_oeis_a362373.main"}

```

## oeis-a362373_R1/WRITEUP.md

```
# OEIS A362373.R1 — Mathematical Writeup

## Target
`OMA.S_oeis_a362373.main`: Surjectivity of every sequence `f : ℕ → ℕ` satisfying `IsA362373 f`.

## Unconditional Core Result
We unconditionally prove:
1. Exact initial values `f 0 = 0`, `f 1 = 1`, `f 2 = 3`, `f 3 = 2`, `f 4 = 6`, `f 5 = 11`, `f 6 = 4`, unconditionally discharging surjectivity for `k ∈ {0, 1, 2, 3, 4, 6}`.
2. Unboundedness `∀ M, ∃ n, M ≤ f n` (`unbounded_of_IsA362373`) via `step_up`.

## Reduction Split
Splits `OMA.S_oeis_a362373.main` cleanly into two non-vacuous, independent parity branches:
- `H1`: Every even integer `k ≥ 8` is attained by `f`.
- `H2`: Every odd integer `k ≥ 5` is attained by `f`.

```
