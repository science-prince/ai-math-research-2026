import OMAStatements.S_oeis_a180638

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Cubing both signed cutoffs preserves the strict upper endpoint.
-- The table is checked exactly: no numerical approximation of roots.

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  have cube (n : ℕ) : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : 3 ≠ 0)
  have M := Odd.strictMono_pow (R := ℝ) (show Odd 3 from ⟨1, rfl⟩)
  repeat' apply And.intro
  all_goals
    rw [OMA.S_oeis_a180638.bound, Int.floor_eq_iff, ← sub_le_iff_le_add',
      ← lt_sub_iff_add_lt', ← M.le_iff_le, ← M.lt_iff_lt, mul_pow, cube]
    norm_num
