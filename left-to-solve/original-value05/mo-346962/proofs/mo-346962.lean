import OMAStatements.S_mo_346962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hSym hSim
  have htr : S.trace = OMA.S_mo_346962.T.trace := by
    rw [hSim, Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  have hdet : S.det = OMA.S_mo_346962.T.det := by
    rw [hSim, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQP,
      Matrix.det_one, one_mul]
  have hTtr : OMA.S_mo_346962.T.trace = 0 := by
    simp [OMA.S_mo_346962.T, Matrix.trace, Fin.sum_univ_two]
  have hTdet : OMA.S_mo_346962.T.det = 1 := by
    simp [OMA.S_mo_346962.T, Matrix.det_fin_two]
  rw [hTtr] at htr
  rw [hTdet] at hdet
  have hStr : S 0 0 + S 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hSdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hS01 : S 1 0 = S 0 1 := by
    have h := congrFun (congrFun hSym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hS11 : S 1 1 = -S 0 0 := by linarith
  rw [hS01, hS11] at hSdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
