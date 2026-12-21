import OMAReductions.R_oeis_a337136_R2_H1_R1

section

open OMA.S_oeis_a337136 OMA.R_oeis_a337136_R2 OMA.R_oeis_a337136_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a337136_R2_H1_R1.H1 := by
  intro a _ N hN hodd k
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    have h0 := hodd N le_rfl
    have hsub1 : N - 2 + 2 * 0 + 1 = N - 1 := by omega
    rw [hsub1]
    omega
  | succ k ih =>
    have h1 := hodd (N + 2 * k + 1) (by omega)
    have h2 := hodd (N + 2 * k + 2) (by omega)
    have e1 : N + 2 * k + 1 - 2 = N - 2 + 2 * k + 1 := by omega
    have e2 : N + 2 * k + 1 - 1 = N - 2 + 2 * (k + 1) := by omega
    have e3 : N + 2 * k + 2 - 2 = N - 2 + 2 * (k + 1) := by omega
    have e4 : N + 2 * k + 2 - 1 = N - 2 + 2 * (k + 1) + 1 := by omega
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    omega

end
