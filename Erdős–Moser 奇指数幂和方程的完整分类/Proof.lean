import FormalConjectures.Wikipedia.ErdosMoser

/-! Independently written odd-exponent pairing proof, 2026-12-01.
   This uses only the definition of powerSum, never the open conjecture. -/
namespace ErdosMoser.OddExponent
open Finset

/-- Pairing i with m+1-i cancels twice the complete odd power sum modulo m+1. -/
theorem paired_sum (k m : ℕ) (hk : Odd k) :
    2 * (∑ i ∈ Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) = 0 := by
  have hr := sum_Ico_reflect (fun i : ℕ => (i : ZMod (m + 1)) ^ k)
    1 (m := m + 1) (n := m + 1) (by omega)
  have hs : (∑ i ∈ Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) =
      -(∑ i ∈ Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) := by
    calc
      _ = ∑ i ∈ Ico 1 (m + 1), ((m + 1 - i : ℕ) : ZMod (m + 1)) ^ k := by
        simpa using hr.symm
      _ = _ := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        rw [Nat.cast_sub (by have := (mem_Ico.mp hi).2; omega),
          ZMod.natCast_self, zero_sub, hk.neg_pow]
  linear_combination hs

/-- A uniform divisor obstruction for the coefficient version of the power-sum equation. -/
theorem coefficient_divisor (k m a : ℕ) (hk : Odd k)
    (h : ErdosMoser.powerSum k m = a * m ^ k) :
    m + 1 ∣ 2 * (a + 1) := by
  by_cases hm : m = 0
  · simp [hm]
  have hp := paired_sum k m hk
  have he : (∑ i ∈ Ico 1 m, (i : ZMod (m + 1)) ^ k) =
      (a : ZMod (m + 1)) * (m : ZMod (m + 1)) ^ k := by
    change (∑ i ∈ Ico 1 m, i ^ k) = a * m ^ k at h
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : ZMod (m + 1))) h
  have hmcast : (m : ZMod (m + 1)) = -1 := by
    have hz := ZMod.natCast_self (m + 1)
    push_cast at hz
    linear_combination hz
  rw [sum_Ico_succ_top (by omega), he, hmcast, hk.neg_one_pow] at hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hp

private lemma pow_pair_strict (x y n : ℕ) (hx : 0 < x) (hy : 0 < y) (hn : 2 ≤ n) :
    x ^ n + y ^ n < (x + y) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
    rw [pow_succ, pow_succ, pow_succ]
    calc
      x ^ n * x + y ^ n * y ≤ (x ^ n + y ^ n) * (x + y) := by
        nlinarith [Nat.zero_le (x ^ n * y), Nat.zero_le (y ^ n * x)]
      _ < (x + y) ^ n * (x + y) := Nat.mul_lt_mul_of_pos_right ih (by omega)

/-- The strict convexity bound, before cancelling the positive m^k factor. -/
theorem twice_sum_lt (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    2 * ErdosMoser.powerSum k m < (m - 1) * m ^ k := by
  have hr : (∑ i ∈ Ico 1 m, (m - i) ^ k) = ∑ i ∈ Ico 1 m, i ^ k := by
    simpa using sum_Ico_reflect (fun i : ℕ => i ^ k) 1 (m := m) (n := m) (by omega)
  have hs : (∑ i ∈ Ico 1 m, (i ^ k + (m - i) ^ k)) < ∑ _i ∈ Ico 1 m, m ^ k := by
    apply sum_lt_sum_of_nonempty (by exact ⟨1, by simp; omega⟩)
    intro i hi
    have hi := mem_Ico.mp hi
    have hxy := pow_pair_strict i (m - i) k (by omega) (by omega) hk
    simpa [Nat.add_sub_of_le (by omega : i ≤ m)] using hxy
  simpa [sum_add_distrib, hr, ErdosMoser.powerSum, Nat.card_Ico, two_mul] using hs

private lemma twice_sum_one (m : ℕ) :
    2 * ErdosMoser.powerSum 1 m = m * (m - 1) := by
  have hr : (∑ i ∈ Ico 1 m, i) = ∑ i ∈ range m, i := by
    by_cases hm : m = 0
    · simp [hm]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
    simp
  simpa [ErdosMoser.powerSum, hr, mul_comm] using sum_range_id_mul_two m

/-- Complete odd-exponent classification for every positive integer coefficient a. -/
theorem coefficient_classification (k m a : ℕ) (hk : Odd k) (hm : 0 < m) (ha : 0 < a)
    (h : ErdosMoser.powerSum k m = a * m ^ k) : k = 1 ∧ m = 2 * a + 1 := by
  have hm2 : 2 ≤ m := by
    by_contra hn
    have hm1 : m = 1 := by omega
    simp [hm1, ErdosMoser.powerSum] at h
    omega
  have hb := Nat.le_of_dvd (by omega : 0 < 2 * (a + 1)) (coefficient_divisor k m a hk h)
  have hk1 : k = 1 := by
    by_contra hn
    have hp := twice_sum_lt k m (by have := hk.pos; omega) hm2
    rw [h, ← mul_assoc] at hp
    have hc : 2 * a < m - 1 := (Nat.mul_lt_mul_right (by positivity : 0 < m ^ k)).mp hp
    omega
  subst k
  have ht := twice_sum_one m
  rw [h, pow_one] at ht
  have hc : 2 * a = m - 1 := by
    apply Nat.eq_of_mul_eq_mul_right hm
    nlinarith [ht]
  exact ⟨rfl, by omega⟩

/-- The original equation's registered odd-exponent branch. -/
theorem classification (k m : ℕ) (hk : Odd k) (hm : 0 < m)
    (h : ErdosMoser.powerSum k m = m ^ k) : k = 1 ∧ m = 3 := by
  simpa using coefficient_classification k m 1 hk hm (by decide) (by simpa using h)

/-- Conversely, the linear exponent gives every positive-coefficient solution. -/
theorem coefficient_classification_iff (k m a : ℕ) (hk : Odd k) (hm : 0 < m) (ha : 0 < a) :
    ErdosMoser.powerSum k m = a * m ^ k ↔ k = 1 ∧ m = 2 * a + 1 := by
  constructor
  · exact coefficient_classification k m a hk hm ha
  · rintro ⟨rfl, rfl⟩
    have ht := twice_sum_one (2 * a + 1)
    simp only [Nat.add_sub_cancel, pow_one] at ht ⊢
    nlinarith

end ErdosMoser.OddExponent

#print axioms ErdosMoser.OddExponent.paired_sum
#print axioms ErdosMoser.OddExponent.coefficient_divisor
#print axioms ErdosMoser.OddExponent.twice_sum_lt
#print axioms ErdosMoser.OddExponent.coefficient_classification
#print axioms ErdosMoser.OddExponent.classification
#print axioms ErdosMoser.OddExponent.coefficient_classification_iff
