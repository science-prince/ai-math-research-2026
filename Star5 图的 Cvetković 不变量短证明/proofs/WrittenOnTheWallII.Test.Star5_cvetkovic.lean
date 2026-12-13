import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test Multiset

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.Star5_cvetkovic := by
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
