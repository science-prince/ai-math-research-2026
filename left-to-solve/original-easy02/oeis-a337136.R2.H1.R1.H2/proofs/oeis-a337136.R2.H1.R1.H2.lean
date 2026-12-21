import OMAReductions.R_oeis_a337136_R2_H1_R1

section

open OMA.S_oeis_a337136 OMA.R_oeis_a337136_R2 OMA.R_oeis_a337136_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a337136_R2_H1_R1.H2 := by
  intro a ha n hn hodd hev
  have hstep := ha.2.2 n hn
  have hpos : 1 ≤ a n := hstep.1.1
  rcases hev with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < a n := by omega
  have hdiv : a n / 2 = m := by omega
  rw [hdiv]
  by_contra hnot
  push Not at hnot
  have hcop : Nat.Coprime 2 (a (n - 2) + a (n - 1)) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact hodd
  have hgcd : Nat.gcd m (a (n - 2) + a (n - 1)) ≠ 1 := by
    have h1 := hstep.1.2.2
    rw [hm, hcop.gcd_mul_left_cancel m] at h1
    exact h1
  have hmem : m ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ m) ∧
      Nat.gcd m (a (n - 2) + a (n - 1)) ≠ 1} :=
    ⟨hm_pos, hnot, hgcd⟩
  have hle : a n ≤ m := hstep.2 hmem
  omega

end
