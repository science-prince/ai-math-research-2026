import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable def cvetkovic (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI A : Matrix α α ℝ := G.adjMatrix ℝ
  letI spectrum : Multiset ℝ := (Matrix.charpoly A).roots
  letI positive_count : ℕ := spectrum.countP (fun x => 0 < x)
  letI negative_count : ℕ := spectrum.countP (fun x => 0 > x)
  letI zero_count : ℕ := spectrum.countP (fun x => 0 = x)
  zero_count + min positive_count negative_count

abbrev PetersenVertex : Type := {s : Finset (Fin 5) // s.card = 2}

def petersenGraph : SimpleGraph PetersenVertex where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hc := s.2
    rw [disjoint_self.mp h] at hc
    simp at hc⟩

instance : DecidableRel petersenGraph.Adj := fun s t =>
  inferInstanceAs (Decidable (Disjoint s.1 t.1))

theorem card_petersenVertex : Fintype.card PetersenVertex = 10 := by decide
end SimpleGraph

namespace WrittenOnTheWallII.Test
open SimpleGraph
abbrev PetersenGraph : SimpleGraph PetersenVertex := petersenGraph
end WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test Multiset

theorem OMA.solution : cvetkovic PetersenGraph = 4 := by
  let A := PetersenGraph.adjMatrix ℚ
  let B : Matrix PetersenVertex (Fin 5) ℚ := fun v i => if i ∈ v.1 then 1 else 0
  let J : Matrix (Fin 5) (Fin 5) ℚ := vecMulVec 1 1
  let D := B * ((1 / 4 : ℚ) • J - 1)
  have hp : A.charpoly = (X - C 1)^5 * (X + C 2)^4 * (X - C 3) := by
    rw [show A = A - 1 - scalar _ (-1) by rw [map_neg, map_one]; abel,
      charpoly_sub_scalar, show A - 1 = D * Bᵀ by decide +kernel,
      charpoly_mul_comm_of_le _ _ (by decide +kernel),
      show Bᵀ * D = J - scalar _ 3 by decide +kernel,
      charpoly_sub_scalar, charpoly_vecMulVec, card_petersenVertex]
    norm_num [dotProduct, Fin.sum_univ_five, smul_eq_C_mul, C_ofNat]
    ring
  rw [cvetkovic, show PetersenGraph.adjMatrix ℝ = A.map (Rat.castHom ℝ) by
      ext i j; simp [A, adjMatrix_apply, apply_ite], charpoly_map, hp]
  norm_num [-map_one, roots_mul, X_sub_C_ne_zero, X_add_C_ne_zero,
    countP_eq_card_filter, filter_nsmul, filter_singleton]

#print axioms OMA.solution
