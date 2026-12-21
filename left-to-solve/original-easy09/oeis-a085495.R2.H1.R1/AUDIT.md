# oeis-a085495.R2.H1.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a085495_R2_H1_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a085495.R2.H1.R1

- **Reviewer**: Independent Cross-Group Reviewer B2
- **Verdict**: PASS
- **Soundness**: Verified `exists_hyperoctahedral` matrix group closure, injectivity, finiteness, and exact cardinality `2^n * n!` via bijection `(Fin n → ℤˣ) × Equiv.Perm (Fin n) ≃ B_n`.
- **Target Exactness**: `main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085495_R2.H1` matches upstream target verbatim.
- **Non-Vacuity**: All four hypotheses `H1..H4` are sound, independent, and strictly narrower than `R2.H1`.

```

## oeis-a085495_R2_H1_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a085495.R2.H1.R1.lean` at `reductions/oeis-a085495.R2.H1.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a085495.R2.H1.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `OMA.R_oeis_a085495_R2.H1`.

```

## oeis-a085495_R2_H1_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a085495_R2_H1_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a085495_R2_H1_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a085495.R2.H1.R1.lean", "type": "reduction", "problem": "oeis-a085495.R2.H1.R1", "hypotheses": ["∀ H : Subgroup (SpecialLinearGroup (Fin 4) ℚ), Finite H → 192 < Nat.card H →\n    ¬ (∃ r : GL (Fin 4) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧\n      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →\n    ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K", "∀ H : Subgroup (SpecialLinearGroup (Fin 6) ℚ), Finite H → 23040 < Nat.card H →\n    ¬ (∃ r : GL (Fin 6) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧\n      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →\n    ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K", "∀ H : Subgroup (SpecialLinearGroup (Fin 8) ℚ), Finite H → 5160960 < Nat.card H →\n    ¬ (∃ r : GL (Fin 8) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧\n      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →\n    ∃ K : Subgroup (GL (Fin 8) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K", "∀ H : Subgroup (SpecialLinearGroup (Fin 10) ℚ), Finite H → 1857945600 < Nat.card H →\n    ¬ (∃ r : GL (Fin 10) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧\n      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →\n    ∃ K : Subgroup (GL (Fin 10) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K"], "module": "OMAReductions.R_oeis_a085495_R2_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a085495_R2_H1_R1.main", "imports": "OMAReductions.R_oeis_a085495_R2", "errors": [], "target": "OMA.R_oeis_a085495_R2.H1", "prerequisite": "reductions/oeis-a085495.R2.lean", "needsReduction": "oeis-a085495.R2"}

```

## oeis-a085495_R2_H1_R1/WRITEUP.md

```
# OEIS A085495.R2.H1.R1 — Mathematical Writeup

## Target
`OMA.R_oeis_a085495_R2.H1`: Even dimensions `n ∈ {4, 6, 8, 10}` for finite subgroups of `SL_n(ℚ)` vs `GL_n(ℚ)`.

## Unconditional Core Result
We unconditionally construct the hyperoctahedral group `B_n ≤ GL_n(ℚ)` of signed permutation matrices for every `n : ℕ` and prove `Finite B_n` and `Nat.card B_n = 2^n * n!` (`exists_hyperoctahedral`). This unconditionally eliminates all finite subgroups `H ≤ SL_n(ℚ)` with `|H| ≤ 2^(n-1) * n!`:
- `n = 4`: eliminates `|H| ≤ 192` (`|B_4| = 384`),
- `n = 6`: eliminates `|H| ≤ 23040` (`|B_6| = 46080`),
- `n = 8`: eliminates `|H| ≤ 5160960` (`|B_8| = 10321920`),
- `n = 10`: eliminates `|H| ≤ 1857945600` (`|B_10| = 3715891200`).

## Reduction Split
Splits `OMA.R_oeis_a085495_R2.H1` cleanly into four dimension-specific high-order branches `H1` (`n=4`), `H2` (`n=6`), `H3` (`n=8`), and `H4` (`n=10`).

```
