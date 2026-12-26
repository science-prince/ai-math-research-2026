import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2

-- Proof of oeis-a214922.R1.H1.R2.H2.R2.H1 via Fermat's sum-of-two-squares theorem.

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H1 := by
  intro m t hm ht hp
  have hmod4 : (m - (4 * t + 1) ^ 3) % 4 = 1 := by
    have hc : (4 * t + 1) ^ 3 % 4 = 1 := by
      have : (4 * t + 1) ^ 3 = 4 * (16 * t ^ 3 + 12 * t ^ 2 + 3 * t) + 1 := by ring
      omega
    omega
  have : Fact (m - (4 * t + 1) ^ 3).Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := m - (4 * t + 1) ^ 3) (by omega)
  exact ⟨x, y, 4 * t + 1, by omega⟩
