import OMAStatements.S_oeis_a180291

-- A180291. Luca Ferrigno's count of arrangements with maximum occupancy n - 1.
-- Source: https://oeis.org/A180291 (13 July 2023).
-- Statement and first Lean proof by @agchua (#23622, #24888).
-- Previous shortenings by @colorcatalyst (#65391) and @Pascallisch (#191337).
-- Credit: @science-prince (this shortening). Apache-2.0, Left to Solve contributors.

open Finset Nat OMA.S_oeis_a180291 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180291.main := by
  intro n hn
  let g (p : Fin n × Fin n) (k : Fin n) :=
    (if k = p.1 then n - 1 else 0) + (if k = p.2 then 1 else 0)
  have total (p) : ∑ k, g p k = n := by
    simp [g, sum_add_distrib, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  have count : a n = n * (n - 1) := by
    have hd : (univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
      simp [offDiag_card, Nat.mul_sub]
    rw [a, ← hd]
    symm
    apply card_bij (fun p _ => g p)
    · intro p hp
      have h := (mem_offDiag.mp hp).2.2
      rw [mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨total p, ?_, p.1, by simp [g, h]⟩
      intro k
      unfold g
      split_ifs <;> omega
    · intro p _ q _ he
      change g p = g q at he
      apply Prod.ext <;> by_contra h
      · have t := congrFun he p.1
        simp only [g, if_neg h] at t
        split_ifs at t <;> omega
      · have t := congrFun he p.2
        simp only [g, if_neg h] at t
        split_ifs at t <;> omega
    · intro f hf
      rw [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hf
      obtain ⟨hs, _, i, hi⟩ := hf
      obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero
        (show ∑ k ∈ univ.erase i, f k ≠ 0 by
          have := add_sum_erase univ f (mem_univ i)
          omega)
      have hji := ne_of_mem_erase hj
      refine ⟨(i, j), by simp [hji.symm], ?_⟩
      -- Two occupied boxes already account for the entire mass.
      have hle : ∀ k ∈ univ, g (i, j) k ≤ f k := by
        intro k _
        simp only [g]
        split_ifs <;> subst_vars <;> omega
      funext k
      exact (sum_eq_sum_iff_of_le hle).mp ((total _).trans hs.symm) k (mem_univ k)
  refine ⟨count, ?_⟩
  rw [count, A000217, two_mul_div_two_of_even (even_mul_succ_self (n - 1)),
    Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.mul_comm]
