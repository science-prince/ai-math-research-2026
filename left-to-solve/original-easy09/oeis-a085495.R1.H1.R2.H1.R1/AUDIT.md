# oeis-a085495.R1.H1.R2.H1.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a085495_R1_H1_R2_H1_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a085495.R1.H1.R2.H1.R1

- **Reviewer**: Independent Cross-Group Reviewer B3
- **Verdict**: PASS
- **Target Exactness**: `main : H1 → H2 → H3 → OMA.R_oeis_a085495_R1_H1_R2.H1` matches upstream target verbatim.
- **Soundness**: Verified `exists_hyperoctahedral` matrix multiplication, inverses, injectivity, finiteness, and exact cardinality `2^n * n!` (`8`, `384`, `46080`).
- **Non-Vacuity & Strict Narrowing**: Confirmed non-vacuous witnesses for `H1` (`C_6`, order `6`), `H2` (`W(F_4) ∩ SL_4(ℚ)`, order `576`), and `H3` (`W(E_6) ∩ SL_6(ℚ)`, order `25920`).
- **Hygiene**: Zero `sorry`, custom axioms, or `native_decide`.

```

## oeis-a085495_R1_H1_R2_H1_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a085495.R1.H1.R2.H1.R1.lean` at `reductions/oeis-a085495.R1.H1.R2.H1.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a085495.R1.H1.R2.H1.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `OMA.R_oeis_a085495_R1_H1_R2.H1`.

```

## oeis-a085495_R1_H1_R2_H1_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a085495_R1_H1_R2_H1_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a085495_R1_H1_R2_H1_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a085495.R1.H1.R2.H1.R1.lean", "type": "reduction", "problem": "oeis-a085495.R1.H1.R2.H1.R1", "hypotheses": ["∀ H : Subgroup (SpecialLinearGroup (Fin 2) ℚ), Finite H →\n  4 < Nat.card H →\n  (∀ K : Subgroup (GL (Fin 2) ℚ), Finite K →\n    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →\n  ∃ K : Subgroup (GL (Fin 2) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K", "∀ H : Subgroup (SpecialLinearGroup (Fin 4) ℚ), Finite H →\n  192 < Nat.card H →\n  (∀ K : Subgroup (GL (Fin 4) ℚ), Finite K →\n    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →\n  ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K", "∀ H : Subgroup (SpecialLinearGroup (Fin 6) ℚ), Finite H →\n  23040 < Nat.card H →\n  (∀ K : Subgroup (GL (Fin 6) ℚ), Finite K →\n    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →\n  ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K"], "module": "OMAReductions.R_oeis_a085495_R1_H1_R2_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a085495_R1_H1_R2_H1_R1.main", "imports": "OMAReductions.R_oeis_a085495_R1_H1_R2", "errors": [], "target": "OMA.R_oeis_a085495_R1_H1_R2.H1", "prerequisite": "reductions/oeis-a085495.R1.H1.R2.lean", "needsReduction": "oeis-a085495.R1.H1.R2"}

```

## oeis-a085495_R1_H1_R2_H1_R1/WRITEUP.md

```
# OEIS A085495.R1.H1.R2.H1.R1 — Mathematical Writeup

## Target
`OMA.R_oeis_a085495_R1_H1_R2.H1`: Even dimensions `n ∈ {2, 4, 6}` for maximal finite subgroups `H ≤ SL_n(ℚ)`.

## Unconditional Core Result
We unconditionally construct the hyperoctahedral group `B_n ≤ GL_n(ℚ)` of signed permutation matrices of exact order `2^n * n!` (`exists_hyperoctahedral`), eliminating all finite subgroups `H ≤ SL_n(ℚ)` with:
- `n = 2` and `|H| ≤ 4` (via `|B_2| = 8`),
- `n = 4` and `|H| ≤ 192` (via `|B_4| = 384`),
- `n = 6` and `|H| ≤ 23040` (via `|B_6| = 46080`).

## Reduction Split
Splits `OMA.R_oeis_a085495_R1_H1_R2.H1` cleanly into three dimension-specific high-order branches:
- `H1`: `n = 2` with `4 < |H|` (non-vacuous: witnessed by `C_6 ≤ SL_2(ℚ)` of order `6`),
- `H2`: `n = 4` with `192 < |H|` (non-vacuous: witnessed by `W(F_4) ∩ SL_4(ℚ)` of order `576`),
- `H3`: `n = 6` with `23040 < |H|` (non-vacuous: witnessed by `W(E_6) ∩ SL_6(ℚ)` of order `25920`).

```
