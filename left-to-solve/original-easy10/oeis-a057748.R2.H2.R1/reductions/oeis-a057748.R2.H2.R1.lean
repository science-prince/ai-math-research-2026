import OMAReductions.R_oeis_a057748_R2

namespace OMA.R_oeis_a057748_R2_H2_R1

open OMA.S_oeis_a057748

private theorem finite_decomps (n : ℕ) :
    ({pq : ℕ × ℕ |
      pq.1 + pq.2 = 2 * n - 1 ∧ IsTwinLucky pq.1 ∧ IsTwinEvenLucky pq.2}).Finite := by
  refine Set.Finite.subset
    (Set.Finite.prod (Set.finite_Iic (2 * n - 1)) (Set.finite_Iic (2 * n - 1))) ?_
  intro pq hpq
  rcases pq with ⟨p, q⟩
  rcases hpq with ⟨hsum, -, -⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

private theorem a_pos_of_witness {n : ℕ}
    (h : ∃ p q : ℕ, p + q = 2 * n - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q) :
    0 < a n := by
  rw [a, Set.ncard_pos (finite_decomps n)]
  rcases h with ⟨p, q, hsum, hp, hq⟩
  exact ⟨(p, q), hsum, hp, hq⟩

/-- Residue class `n ≡ 1 (mod 6)`, i.e. `2 * n - 1 = 12 * k + 1` (`k ≥ 500`, `n ≥ 3001`). -/
def H1 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ∃ p q : ℕ, p + q = 12 * k + 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

/-- Residue class `n ≡ 3 (mod 6)`, i.e. `2 * n - 1 = 12 * k + 5` (`k ≥ 500`, `n ≥ 3003`). -/
def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ∃ p q : ℕ, p + q = 12 * k + 5 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

/-- Residue class `n ≡ 5 (mod 6)`, i.e. `2 * n - 1 = 12 * k + 9` (`k ≥ 500`, `n ≥ 3005`). -/
def H3 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ∃ p q : ℕ, p + q = 12 * k + 9 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a057748_R2.H2 := by
  intro h1 h2 h3 n hn hodd
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hcases : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hcases with h1m | h3m | h5m
  · rcases h1 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩
  · rcases h2 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩
  · rcases h3 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩

end OMA.R_oeis_a057748_R2_H2_R1
