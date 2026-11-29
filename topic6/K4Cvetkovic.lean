/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
The Cvetkovic definition is reproduced from the pinned upstream source.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

/-!
# The Cvetkovic value of the complete graph on four vertices
The definition below is copied from Formal Conjectures commit 9097e2f90e66.
The accepted submission is preserved separately in submission/.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
Given a simple graph `G` with adjacency matrix `A`, this is the number `n₀ + min n₊ n₋` where:
- `n₀` is the multiplicity of zero as an eigenvalue of `A`
- `n₊` is the number of positive eigenvalues of `A` (counting multiplicities)
- `n₋` is the number of negative eigenvalues of `A` (counting multiplicities)
-/
noncomputable def cvetkovic (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI A : Matrix α α ℝ := G.adjMatrix ℝ
  letI spectrum : Multiset ℝ := (Matrix.charpoly A).roots
  letI positive_count : ℕ := spectrum.countP (fun x => 0 < x)
  letI negative_count : ℕ := spectrum.countP (fun x => 0 > x)
  letI zero_count : ℕ := spectrum.countP (fun x => 0 = x)
  zero_count + min positive_count negative_count

end SimpleGraph

open Polynomial

theorem OMA.K4_charpoly :
    ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ).charpoly = (X - C 3) * (X - C (-1)) ^ 3 := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
  ring

theorem OMA.solution : SimpleGraph.cvetkovic (SimpleGraph.completeGraph (Fin 4)) = 1 := by
  unfold SimpleGraph.cvetkovic
  rw [OMA.K4_charpoly, roots_mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow 3)).ne_zero,
    roots_pow, roots_X_sub_C, roots_X_sub_C]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_nsmul, Multiset.filter_singleton]
