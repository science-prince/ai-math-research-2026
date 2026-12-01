import FormalConjectures.Wikipedia.RamanujanTau

/-! Factors of higher index leave the linear coefficient unchanged. -/

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from prenjith (PR #58316); earlier proofs by eitanteperman,
-- tannerbahora and sitrucp (PRs #185, #10685 and #41924).
open PowerSeries PowerSeries.WithPiTopology Finset RamanujanTau

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  obtain ⟨s, hs⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  change coeff (1 + 1) (X * _) = _
  rw [coeff_succ_X_mul, ← hs _ (subset_insert 1 s)]
  clear hs
  induction s using Finset.induction_on with
  | empty => simp [coeff_one_pow]
  | insert i s hi ih =>
    by_cases e : i = 1
    · simpa [e] using ih
    · rw [insert_comm, prod_insert (by simp [*])]
      simp [coeff_one_mul, coeff_one_pow, coeff_X_pow, @eq_comm ℕ 1, *]
