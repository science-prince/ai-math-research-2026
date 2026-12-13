import OMAStatements.S_mo_134290

/-
The functional equation of Hofstadter's Q sequence, cubic gluing only.
Source: Stefan Kohl, https://mathoverflow.net/questions/134290
Statement and earlier proof: @Genbox (lefttosolve2/open-math-agents #88254, #88289).
The same earlier file also appears in #266385.
Credit: @science-prince (short proof). Licensed under Apache-2.0.

With b = (√89 - 9)/4 in [0, 1/4], the cubic is
  7/8 + (2x - 3)²/8 - b + b ((3 - x)(x - 1)² + (x - 2)²).
Thus one lower bound works on the entire half-line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  rintro a rfl p h
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 89 by norm_num)
  rw [funext h]
  refine ⟨by ring, by ring, by ring, ?_, fun x hx => ?_⟩
  · simp (disch := fun_prop)
    linear_combination -s / 16
  · obtain ⟨l, u⟩ : 9 ≤ Real.sqrt 89 ∧ Real.sqrt 89 ≤ 10 := by
      constructor <;> nlinarith [Real.sqrt_nonneg 89]
    linarith only [u, sq_nonneg (2 * x - 3), mul_nonneg (sub_nonneg.mpr l)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x - 1))) (sq_nonneg (x - 2)))]
