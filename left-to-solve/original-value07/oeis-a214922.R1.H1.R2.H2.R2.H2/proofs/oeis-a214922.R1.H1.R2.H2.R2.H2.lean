import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2

-- Proof of oeis-a214922.R1.H1.R2.H2.R2.H2 via Fermat's sum-of-two-squares theorem.

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H2 := by
  intro m t hm ht hp
  set p := (m - (2 * t) ^ 3) / 2 with hp_def
  have hcube : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
  have hdiff_mod : (m - (2 * t) ^ 3) % 8 = 2 := by omega
  have hdiff_eq : m - (2 * t) ^ 3 = 2 * p := by omega
  have hp_mod4 : p % 4 = 1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases le_total b a with hba | hab_le
  · refine ⟨a + b, a - b, 2 * t, ?_⟩
    have h2 : (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
      zify [hba]; ring
    omega
  · refine ⟨a + b, b - a, 2 * t, ?_⟩
    have h2 : (a + b) ^ 2 + (b - a) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
      zify [hab_le]; ring
    omega
