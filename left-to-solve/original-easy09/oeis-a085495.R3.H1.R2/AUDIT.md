# oeis-a085495.R3.H1.R2 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a085495_R3_H1_R2/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a085495.R3.H1.R2

- **Reviewer**: Independent Cross-Group Reviewer A2
- **Verdict**: PASS
- **Soundness**: Verified `-I_n` central involution argument for odd `n` (`det(-I_n) = -1 ≠ 1`, so `-I_n ∉ SL_n(ℚ)`, giving `K = G ∪ z G` of order `2|G|`).
- **Target Exactness**: `main : H1 → H2 → OMA.R_oeis_a085495_R3.H1` matches upstream `R_oeis_a085495_R3.H1` verbatim.
- **Non-Vacuity**: Both `H1` and `H2` are mathematically sound, non-vacuous, and strictly narrower than the parent target.
- **PR Collision Check**: Non-overlapping with open PR `#312129` (which targets `R1`).

```

## oeis-a085495_R3_H1_R2/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a085495.R3.H1.R2.lean` at `reductions/oeis-a085495.R3.H1.R2.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a085495.R3.H1.R2.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `OMA.R_oeis_a085495_R3.H1`.

```

## oeis-a085495_R3_H1_R2/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a085495_R3_H1_R2
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a085495_R3_H1_R2.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a085495.R3.H1.R2.lean", "type": "reduction", "problem": "oeis-a085495.R3.H1.R2", "hypotheses": ["∀ n : ℕ, (n = 2 ∨ n = 4 ∨ n = 6) →\n    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →\n    (∀ x : G, GeneralLinearGroup.det x.val = 1) →\n    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →\n    (∀ W : Submodule ℚ (Fin n → ℚ),\n      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →\n    False", "∀ n : ℕ, (n = 8 ∨ n = 10) →\n    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →\n    (∀ x : G, GeneralLinearGroup.det x.val = 1) →\n    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →\n    (∀ W : Submodule ℚ (Fin n → ℚ),\n      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →\n    Nat.card G ≤ 28800"], "module": "OMAReductions.R_oeis_a085495_R3_H1_R2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a085495_R3_H1_R2.main", "imports": "OMAReductions.R_oeis_a085495_R3", "errors": [], "target": "OMA.R_oeis_a085495_R3.H1", "prerequisite": "reductions/oeis-a085495.R3.lean", "needsReduction": "oeis-a085495.R3"}

```

## oeis-a085495_R3_H1_R2/WRITEUP.md

```
# OEIS A085495.R3.H1.R2 — Mathematical Writeup

## Target
`OMA.R_oeis_a085495_R3.H1`: For `n ∈ {1, 2, ..., 11}`, every finite subgroup `H ≤ SL_n(ℚ)` maximal among finite subgroups of `GL_n(ℚ)` admits a finite subgroup `K ≤ GL_n(ℚ)` with `2 * |H| ≤ |K|` (or specifically satisfies the bounded-dimension reduction target).

## Unconditional Core Result
We unconditionally eliminate **all odd dimensions `n ∈ {1, 3, 5, 7, 9, 11}`** by showing that the central involution `-I_n ∈ GL_n(ℚ)` has determinant `(-1)^n = -1`, hence `-I_n ∉ SL_n(ℚ)`, and therefore adjoins to `G = H.map toGL` to form a finite subgroup `K = G ∪ (-I_n) G ≤ GL_n(ℚ)` of exact order `2 * |G| = 2 * |H|`, strictly containing `G` and contradicting maximality of `H` in `GL_n(ℚ)`.

## Reduction Split
- `H1`: Even dimensions `n ∈ {2, 4, 6}` (no maximal `SL_n(ℚ)` finite subgroup violates the bound).
- `H2`: Even dimensions `n ∈ {8, 10}` (`|G| ≤ 28800` bound reduction).

```
