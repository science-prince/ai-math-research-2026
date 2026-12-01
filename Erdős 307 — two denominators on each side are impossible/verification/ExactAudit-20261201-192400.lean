import FormalConjectures.ErdosProblems.«307»

/-! Two denominators different from one have reciprocal sum at most 5/6.
The product of two such sums is at most 25/36, excluding a two-by-two solution of Erdős 307. -/

namespace OMA

private lemma reciprocal_le (n k : ℕ) (hk : 0 < k)
    (hn : n = 0 ∨ k ≤ n) : (n : ℚ)⁻¹ ≤ (k : ℚ)⁻¹ := by
  rcases hn with rfl | hn
  · simp only [Nat.cast_zero, inv_zero]
    positivity
  · have hkp : (0 : ℚ) < k := by exact_mod_cast hk
    have hnp : (0 : ℚ) < n := by exact_mod_cast (lt_of_lt_of_le hk hn)
    exact (inv_le_inv₀ hnp hkp).2 (by exact_mod_cast hn)

theorem reciprocal_pair_le_five_sixths (a b : ℕ) (hab : a ≠ b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 5 / 6 := by
  by_cases ha0 : a = 0
  · have hb := reciprocal_le b 2 (by omega) (by omega)
    simp only [ha0, Nat.cast_zero, inv_zero, zero_add]
    norm_num at hb ⊢
    linarith
  by_cases hb0 : b = 0
  · have ha := reciprocal_le a 2 (by omega) (by omega)
    simp only [hb0, Nat.cast_zero, inv_zero, add_zero]
    norm_num at ha ⊢
    linarith
  rcases lt_or_gt_of_ne hab with hab | hba
  · have ha := reciprocal_le a 2 (by omega) (by omega)
    have hb := reciprocal_le b 3 (by omega) (by omega)
    norm_num at ha hb ⊢
    linarith
  · have ha := reciprocal_le a 3 (by omega) (by omega)
    have hb := reciprocal_le b 2 (by omega) (by omega)
    norm_num at ha hb ⊢
    linarith

theorem reciprocal_sum_le_five_sixths_of_card_eq_two (s : Finset ℕ)
    (hcard : s.card = 2) (hone : 1 ∉ s) :
    (∑ n ∈ s, (n : ℚ)⁻¹) ≤ 5 / 6 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha1 : a ≠ 1 := by intro h; apply hone; simp [h]
  have hb1 : b ≠ 1 := by intro h; apply hone; simp [h]
  simpa [hab] using reciprocal_pair_le_five_sixths a b hab ha1 hb1

theorem two_denominator_product_bound (P Q : Finset ℕ)
    (hP1 : 1 ∉ P) (hQ1 : 1 ∉ Q) (hPc : P.card = 2) (hQc : Q.card = 2) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ 25 / 36 := by
  have hP := reciprocal_sum_le_five_sixths_of_card_eq_two P hPc hP1
  have hQ := reciprocal_sum_le_five_sixths_of_card_eq_two Q hQc hQ1
  have hQnonneg : 0 ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by positivity
  calc
    _ ≤ (5 / 6) * (∑ q ∈ Q, (q : ℚ)⁻¹) :=
      mul_le_mul_of_nonneg_right hP hQnonneg
    _ ≤ (5 / 6) * (5 / 6) :=
      mul_le_mul_of_nonneg_left hQ (by norm_num)
    _ = 25 / 36 := by norm_num

theorem Erdos307_two_denominators_each_side :
    ∀ P Q : Finset ℕ, 0 ∉ P ∩ Q → 1 ∉ P ∪ Q →
      P.card = 2 → Q.card = 2 → Set.Pairwise (↑P : Set ℕ) Nat.Coprime →
      Set.Pairwise (↑Q : Set ℕ) Nat.Coprime →
      (1 : ℚ) ≠ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  intro P Q _ h1 hPc hQc _ _ heq
  have hP1 : 1 ∉ P := fun h => h1 (Finset.mem_union.mpr (Or.inl h))
  have hQ1 : 1 ∉ Q := fun h => h1 (Finset.mem_union.mpr (Or.inr h))
  have hbound := two_denominator_product_bound P Q hP1 hQ1 hPc hQc
  rw [← heq] at hbound
  norm_num at hbound

end OMA


example : ∀ P Q : Finset ℕ, 0 ∉ P ∩ Q → 1 ∉ P ∪ Q →
    P.card = 2 → Q.card = 2 → Set.Pairwise (↑P : Set ℕ) Nat.Coprime →
    Set.Pairwise (↑Q : Set ℕ) Nat.Coprime →
    (1 : ℚ) ≠ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) :=
  @_root_.OMA.Erdos307_two_denominators_each_side

-- Check the original parent type without using its unproved declaration as a proof.
example : (type_of% @_root_.Erdos307.erdos_307.variants.coprime_one_notMem) =
    (∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧
      1 < P.card ∧ 1 < Q.card ∧ Set.Pairwise (↑P : Set ℕ) Nat.Coprime ∧
      Set.Pairwise (↑Q : Set ℕ) Nat.Coprime ∧
      (1 : ℚ) = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := rfl
#print axioms OMA.reciprocal_pair_le_five_sixths
#print axioms OMA.reciprocal_sum_le_five_sixths_of_card_eq_two
#print axioms OMA.two_denominator_product_bound
#print axioms OMA.Erdos307_two_denominators_each_side
