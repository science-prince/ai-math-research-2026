import OMAReductions.R_oeis_a363198_R1_H1_R1

section

open OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1 OMA.R_oeis_a363198_R1_H1_R1

private lemma period3_mod2 (f : ℕ → ℕ) (N : ℕ) (hN : 4 ≤ N)
    (hper : ∀ n, N ≤ n → f n % 2 = f (n - 3) % 2) :
    ∀ n, N - 3 ≤ n →
      f n % 2 =
        if n % 3 = (N - 3) % 3 then f (N - 3) % 2
        else if n % 3 = (N - 2) % 3 then f (N - 2) % 2
        else f (N - 1) % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < N
    · have hcase : n = N - 3 ∨ n = N - 2 ∨ n = N - 1 := by omega
      rcases hcase with rfl | rfl | rfl
      · simp
      · have hne : (N - 2) % 3 ≠ (N - 3) % 3 := by omega
        simp [hne]
      · have hne1 : (N - 1) % 3 ≠ (N - 3) % 3 := by omega
        have hne2 : (N - 1) % 3 ≠ (N - 2) % 3 := by omega
        simp [hne1, hne2]
    · have hge : N ≤ n := by omega
      rw [hper n hge, ih (n - 3) (by omega) (by omega)]
      have hmod : (n - 3) % 3 = n % 3 := by omega
      rw [hmod]

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H1 := by
  intro f _ N hN hodd
  have hper : ∀ n, N ≤ n → f n % 2 = f (n - 3) % 2 := by
    intro n hn
    have h1 := hodd n hn
    have h2 := hodd (n + 1) (by omega)
    have e1 : n + 1 - 1 = n := by omega
    have e2 : n + 1 - 2 = n - 1 := by omega
    have e3 : n + 1 - 3 = n - 2 := by omega
    rw [e1, e2, e3] at h2
    omega
  refine ⟨hper, ?_⟩
  have hsum : ¬ 2 ∣ f (N - 1) + f (N - 2) + f (N - 3) := hodd N le_rfl
  have hmod := period3_mod2 f N hN hper
  have ha : f (N - 3) % 2 = 0 ∨ f (N - 3) % 2 = 1 := by omega
  have hb : f (N - 2) % 2 = 0 ∨ f (N - 2) % 2 = 1 := by omega
  have hc : f (N - 1) % 2 = 0 ∨ f (N - 1) % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> rcases hc with hc0 | hc1
  · exfalso; omega
  · right
    refine ⟨(N - 1) % 3, Nat.mod_lt _ (by omega), fun n hn => ?_⟩
    rw [hmod n hn, ha0, hb0, hc1]
    split_ifs <;> omega
  · right
    refine ⟨(N - 2) % 3, Nat.mod_lt _ (by omega), fun n hn => ?_⟩
    rw [hmod n hn, ha0, hb1, hc0]
    split_ifs <;> omega
  · exfalso; omega
  · right
    refine ⟨(N - 3) % 3, Nat.mod_lt _ (by omega), fun n hn => ?_⟩
    rw [hmod n hn, ha1, hb0, hc0]
    split_ifs <;> omega
  · exfalso; omega
  · exfalso; omega
  · left
    intro n hn
    rw [hmod n hn, ha1, hb1, hc1]
    split_ifs <;> rfl

end
