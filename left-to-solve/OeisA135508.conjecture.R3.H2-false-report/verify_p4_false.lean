import OMAReductions.R_OeisA135508_conjecture_R3

theorem p4_step_is_false : ¬ OMA.R_OeisA135508_conjecture_R3.H2 := by
  intro h
  have h1 : ¬ Nat.Prime 9 := by decide
  have h2 : (9 + 2).Prime := by decide
  have h3 : (9 : ℕ).primeFactorsList.length ≤ 2 := by
    have hp3 : Nat.Prime 3 := by decide
    have hpow : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [hpow, hp3.primeFactorsList_pow]
    simp
  have hmf : (9 : ℕ).minFac = 3 := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd (by omega) (by decide : 3 ∣ 9)
    · have h2nd : ¬ 2 ∣ 9 := by decide
      have hp := Nat.minFac_prime (by omega : (9 : ℕ) ≠ 1)
      have hge := hp.two_le
      have hdvd := Nat.minFac_dvd 9
      by_contra hlt
      have : (9 : ℕ).minFac = 2 := by omega
      rw [this] at hdvd
      exact h2nd hdvd
  have h4 : 9 < (9 : ℕ).minFac ^ 4 := by rw [hmf]; norm_num
  obtain ⟨q, s, hqp, hqdvd, hsp, hslt, hscomp, hqdvd_s⟩ := h 9 (by omega) h1 h2 h3 h4
  have hq3 : q = 3 := by
    have hqle : q ≤ 9 := Nat.le_of_dvd (by omega) hqdvd
    interval_cases q <;> first | exact absurd hqp (by decide) | exact absurd hqdvd (by decide) | rfl
  subst hq3
  interval_cases s <;> first
    | exact absurd hsp (by decide)
    | exact absurd hqdvd_s (by decide)
    | exact hscomp (by decide)

#print axioms p4_step_is_false
