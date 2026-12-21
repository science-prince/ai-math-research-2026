import OMAReductions.R_oeis_a363198_R1_H1_R1

section

open OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1 OMA.R_oeis_a363198_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H2 := by
  intro f hf n hn hodd hev
  have hstep := hf.2 n hn
  have hpos : 0 < f n := hstep.1.1
  rcases hev with ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  have hm_lt : m < f n := by omega
  have hdiv : f n / 2 = m := by omega
  rw [hdiv]
  by_contra hnot
  push Not at hnot
  have hcop : Nat.Coprime 2 (f (n - 1) + f (n - 2) + f (n - 3)) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact hodd
  have hgcd : 1 < Nat.gcd m (f (n - 1) + f (n - 2) + f (n - 3)) := by
    have h1 := hstep.1.2.2
    rw [hm, hcop.gcd_mul_left_cancel m] at h1
    exact h1
  have hmem : m ∈ {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n → f j ≠ m) ∧
      1 < Nat.gcd m (f (n - 1) + f (n - 2) + f (n - 3))} :=
    ⟨hm_pos, hnot, hgcd⟩
  have hle : f n ≤ m := hstep.2 hmem
  omega

end
