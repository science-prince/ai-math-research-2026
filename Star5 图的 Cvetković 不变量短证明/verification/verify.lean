import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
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
end SimpleGraph

namespace WrittenOnTheWallII.Test
open SimpleGraph
abbrev Star5 : SimpleGraph (Fin 1 ⊕ Fin 5) := completeBipartiteGraph (Fin 1) (Fin 5)
instance : DecidableRel Star5.Adj := by unfold Star5 completeBipartiteGraph; infer_instance
end WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test Multiset

theorem OMA.solution : cvetkovic Star5 = 5 := by
  let A : Matrix (Fin 1 ⊕ Fin 5) (Fin 2) ℝ := fun i j => if i.isLeft = (j == 0) then 1 else 0
  let B : Matrix (Fin 2) (Fin 1 ⊕ Fin 5) ℝ := fun i j => if j.isRight = (i == 0) then 1 else 0
  have hp : (Star5.adjMatrix ℝ).charpoly = X^4 * ((X - C √5) * (X + C √5)) := by
    rw [show Star5.adjMatrix ℝ = A * B by
        ext (_|_) (_|_) <;> (rw [mul_apply]; simp [Star5, Fin.sum_univ_two, A, B]),
      charpoly_mul_comm_of_le _ _ (by decide),
      show B * A = !![0, 5; 1, 0] by
        ext i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_five, A, B]]
    simp [charpoly, charmatrix, det_fin_two]; ring_nf; rw [← map_pow]; norm_num
  have h : 0 < √5 := by positivity
  simp [cvetkovic, hp, roots_mul, X_sub_C_ne_zero, X_add_C_ne_zero, h, h.ne, h.asymm,
    countP_eq_card_filter, filter_nsmul, filter_singleton]

#print axioms OMA.solution
