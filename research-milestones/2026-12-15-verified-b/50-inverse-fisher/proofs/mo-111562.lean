import OMAStatements.S_mo_111562

open OMA.S_mo_111562

-- Keep the established three-point family. Every upper bound for the
-- absolute errors already bounds the entire parameter interval.
theorem OMA.solution : type_of% @OMA.S_mo_111562.main := by
  constructor
  · simp only [sub_zero, Real.norm_eq_abs]
    refine IsLUB.csSup_eq ⟨?_, ?_⟩ ⟨_, 0, by norm_num [Θ], rfl⟩
    · rintro _ ⟨x, ⟨h, _⟩, rfl⟩
      exact (abs_lt.mpr h).le
    · intro b hb
      refine (isLUB_Ioo (show -(1/4 : ℝ) < 1/4 by norm_num)).2 ?_
      intro x hx
      have h : |x| < 1/4 := abs_lt.mpr hx
      exact (le_abs_self x).trans (hb ⟨x, ⟨hx, h.le.trans (by norm_num)⟩, rfl⟩)
  · rintro a ⟨l, u⟩
    refine ⟨fun t => ![(a-t)/2, 1-a, (a+t)/2], ?_, ?_⟩
    · rintro θ ⟨hl, hu⟩
      refine ⟨?_, ?_⟩
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · fin_cases i <;> dsimp <;> linarith
        · fin_cases i <;> simp [y, abs_le] <;> constructor <;> linarith
        · fin_cases i <;> dsimp <;> fun_prop
      · constructor <;> simp [Fin.sum_univ_three, y] <;> ring
    · simp [Fin.sum_univ_three]
      field_simp
      ring
