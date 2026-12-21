import OMAStatements.S_oeis_a163846

open OMA.S_oeis_a163846

namespace OMA.R_oeis_a163846_R2

/-- Every prime `p > 7` admits a symmetric prime pair `(2 * p - q, q)` with
lower endpoint `2 * p - q > 3` (equivalently `q < 2 * p - 3`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q < 2 * p - 3 ∧ (2 * p - q).Prime

/-- Anchor connectivity of class `C` from `5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → C p → Relation.ReflTransGen Adj 5 p

/-- Anchor connectivity of class `¬ C` from `13`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ¬ C p → Relation.ReflTransGen Adj 13 p

private lemma mod_three_eq_of_sum_two_mul {p q r : ℕ}
    (hp : p % 3 ≠ 0) (hq : q % 3 ≠ 0) (hr : r % 3 ≠ 0) (hsum : q + r = 2 * p) :
    p % 3 = q % 3 := by
  have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq' : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hp' with h1 | h2 <;> rcases hq' with h3 | h4 <;> omega

private lemma prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 ≠ 0 := by
  intro hmod
  have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3p <;> omega

private lemma g_five : g 5 = 7 := by
  unfold g
  have h7 : 7 ∈ {q : ℕ | q.Prime ∧ 5 < q ∧ q < 2 * 5 ∧ (2 * 5 - q).Prime} :=
    ⟨by decide, by decide, by decide, by decide⟩
  refine le_antisymm (Nat.sInf_le h7) (le_csInf ⟨7, h7⟩ ?_)
  intro q hq
  rcases hq with ⟨hqp, h5q, -, -⟩
  by_cases h7q : 7 ≤ q
  · exact h7q
  · have : q = 6 := by omega
    subst this
    exact absurd hqp (by decide)

private lemma g_seven : g 7 = 11 := by
  unfold g
  have h11 : 11 ∈ {q : ℕ | q.Prime ∧ 7 < q ∧ q < 2 * 7 ∧ (2 * 7 - q).Prime} :=
    ⟨by decide, by decide, by decide, by decide⟩
  refine le_antisymm (Nat.sInf_le h11) (le_csInf ⟨11, h11⟩ ?_)
  intro q hq
  rcases hq with ⟨hqp, h7q, -, -⟩
  by_cases h11q : 11 ≤ q
  · exact h11q
  · have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)

private lemma C_iff_of_g_eq (h1 : H1) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q) (hg : g p = q) :
    C p ↔ C q := by
  by_cases hp5 : p = 5
  · subst hp5
    have hq7 : q = 7 := by rw [← hg, g_five]
    subst hq7
    simp [C]
  · by_cases hp7 : p = 7
    · subst hp7
      have hq11 : q = 11 := by rw [← hg, g_seven]
      subst hq11
      simp [C]
    · have hp7_lt : 7 < p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
        omega
      rcases h1 p hp hp7_lt with ⟨q₀, hq₀p, hq₀gt, hq₀lt, hq₀sub⟩
      have hq₀mem : q₀ ∈ {r : ℕ | r.Prime ∧ p < r ∧ r < 2 * p ∧ (2 * p - r).Prime} :=
        ⟨hq₀p, hq₀gt, by omega, hq₀sub⟩
      have hgp_le : g p ≤ q₀ := Nat.sInf_le hq₀mem
      have hgp_mem : g p ∈ {r : ℕ | r.Prime ∧ p < r ∧ r < 2 * p ∧ (2 * p - r).Prime} :=
        Nat.sInf_mem ⟨q₀, hq₀mem⟩
      have hq_gt_p : p < q := by rw [← hg]; exact hgp_mem.2.1
      have hq_lt_2p3 : q < 2 * p - 3 := by rw [← hg]; omega
      have hsub_prime : (2 * p - q).Prime := by rw [← hg]; exact hgp_mem.2.2.2
      have hsub_gt3 : 3 < 2 * p - q := by omega
      have hp_mod : p % 3 ≠ 0 := prime_mod_three_ne_zero hp hp3
      have hq_mod : q % 3 ≠ 0 := prime_mod_three_ne_zero hq hq3
      have hsub_mod : (2 * p - q) % 3 ≠ 0 := prime_mod_three_ne_zero hsub_prime hsub_gt3
      have hmod_eq : p % 3 = q % 3 :=
        mod_three_eq_of_sum_two_mul hp_mod hq_mod hsub_mod (by omega)
      unfold C
      constructor
      · intro hCp
        right
        rcases hCp with h | h <;> omega
      · intro hCq
        right
        rcases hCq with h | h <;> omega

private lemma adj_C_iff (h1 : H1) {p q : ℕ} (h : Adj p q) : C p ↔ C q := by
  rcases h with ⟨hp, hq, hp3, hq3, hg | hg⟩
  · exact C_iff_of_g_eq h1 hp hq hp3 hq3 hg
  · exact (C_iff_of_g_eq h1 hq hp hq3 hp3 hg).symm

private lemma C_iff_of_reflTransGen (h1 : H1) {p q : ℕ}
    (h : Relation.ReflTransGen Adj p q) : C p ↔ C q := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hadj ih => exact ih.trans (adj_C_iff h1 hadj)

private lemma adj_symm {p q : ℕ} (h : Adj p q) : Adj q p := by
  rcases h with ⟨hp, hq, hp3, hq3, hgp | hgq⟩
  · exact ⟨hq, hp, hq3, hp3, Or.inr hgp⟩
  · exact ⟨hq, hp, hq3, hp3, Or.inl hgq⟩

private lemma reflTransGen_adj_symm {p q : ℕ}
    (h : Relation.ReflTransGen Adj p q) : Relation.ReflTransGen Adj q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (adj_symm hadj) ih

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a163846.main := by
  intro h1 h2 h3 p q hp hq hp3 hq3
  constructor
  · exact C_iff_of_reflTransGen h1
  · intro hC
    by_cases hCp : C p
    · have hCq : C q := hC.mp hCp
      exact (reflTransGen_adj_symm (h2 p hp hp3 hCp)).trans (h2 q hq hq3 hCq)
    · have hCq : ¬ C q := fun h => hCp (hC.mpr h)
      exact (reflTransGen_adj_symm (h3 p hp hp3 hCp)).trans (h3 q hq hq3 hCq)

end OMA.R_oeis_a163846_R2
