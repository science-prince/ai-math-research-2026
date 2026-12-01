import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1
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


/-! Original platform H1, restored as a corollary of the positive-coefficient theorem. -/
theorem OMA.solution : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro k m _hk hm hodd heq
  exact _root_.ErdosMoser.OddExponent.classification k m hodd hm heq

example : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := _root_.OMA.solution
example : ∀ k m : ℕ, 0 < k → 0 < m → Odd k →
    _root_.ErdosMoser.powerSum k m = m ^ k → k = 1 ∧ m = 3 := _root_.OMA.solution

-- Inspect only the TYPE of the open parent, without using its proof value.
example : (type_of% @_root_.ErdosMoser.erdos_moser_conjecture) =
    (∀ k m : ℕ, 0 < k → 0 < m → _root_.ErdosMoser.powerSum k m = m ^ k →
      k = 1 ∧ m = 3) := rfl

-- Expanded independent root target, including all positivity hypotheses.
example : ∀ k m a : ℕ, Odd k → 0 < m → 0 < a →
    ((∑ i ∈ Finset.Ico 1 m, i ^ k) = a * m ^ k ↔ k = 1 ∧ m = 2 * a + 1) :=
  _root_.ErdosMoser.OddExponent.coefficient_classification_iff
example : ∀ k m a : ℕ, Odd k →
    (∑ i ∈ Finset.Ico 1 m, i ^ k) = a * m ^ k → m + 1 ∣ 2 * (a + 1) :=
  _root_.ErdosMoser.OddExponent.coefficient_divisor

#print axioms OMA.solution
#print axioms ErdosMoser.OddExponent.paired_sum
#print axioms ErdosMoser.OddExponent.coefficient_divisor
#print axioms ErdosMoser.OddExponent.twice_sum_lt
#print axioms ErdosMoser.OddExponent.coefficient_classification
#print axioms ErdosMoser.OddExponent.classification
#print axioms ErdosMoser.OddExponent.coefficient_classification_iff

namespace BaselineMain

-- Step ErdosMoser.erdos_moser_conjecture.R1.H1: hypothesis H1 of reduction ErdosMoser.erdos_moser_conjecture.R1
-- Credit: @ivillar
-- H1 := ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → k = 1 ∧ m = 3
--
-- For odd k, pairing i with (m - 1) - i shows (m - 1) ∣ 2 * powerSum k m. If the sum equals
-- m ^ k, coprimality of m - 1 and m forces m - 1 ∣ 2, so m ≤ 3, and only (k, m) = (1, 3) works.

namespace OMA.ErdosMoserH1

lemma powerSum_eq_range (k m : ℕ) (hk : 0 < k) :
    ErdosMoser.powerSum k m = ∑ i ∈ Finset.range m, i ^ k := by
  unfold ErdosMoser.powerSum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    simp [Nat.zero_pow hk]

lemma dvd_two_mul (k n : ℕ) (hk : Odd k) :
    n ∣ 2 * ∑ i ∈ Finset.range (n + 1), i ^ k := by
  have hrefl : ∑ i ∈ Finset.range (n + 1), (n - i) ^ k = ∑ i ∈ Finset.range (n + 1), i ^ k := by
    have := Finset.sum_range_reflect (fun i => i ^ k) (n + 1)
    simpa using this
  have h2 : 2 * ∑ i ∈ Finset.range (n + 1), i ^ k =
      ∑ i ∈ Finset.range (n + 1), (i ^ k + (n - i) ^ k) := by
    rw [Finset.sum_add_distrib, hrefl]
    ring
  rw [h2]
  apply Finset.dvd_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := Odd.nat_add_dvd_pow_add_pow i (n - i) hk
  rwa [Nat.add_sub_cancel' hin] at this

end OMA.ErdosMoserH1

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  unfold OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1
  intro k m hk hm hodd hsum
  rw [OMA.ErdosMoserH1.powerSum_eq_range k m hk] at hsum
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hdvd := OMA.ErdosMoserH1.dvd_two_mul k n hodd
  rw [hsum] at hdvd
  have hcop : Nat.Coprime n ((n + 1) ^ k) := by
    apply Nat.Coprime.pow_right
    simp
  have hn2 : n ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
  have hnle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hn2
  interval_cases n
  · simp [Finset.sum_range_succ, Nat.zero_pow hk] at hsum
  · simp [Finset.sum_range_succ, Nat.zero_pow hk] at hsum
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · simp [Finset.sum_range_succ, Nat.zero_pow hk] at hsum
    refine ⟨?_, rfl⟩
    by_contra hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h1 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_add, pow_add] at hsum
    omega
end BaselineMain
example : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := _root_.BaselineMain.OMA.solution
#print axioms BaselineMain.OMA.solution

namespace BaselinePR

/-!
For odd exponents, pair i with n - i in the sum through n. The resulting
divisibility bounds n by 2. This streamlines the proof by @ivillar.
-/

open Finset in
theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro k m hk hm ho hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum : ∑ i ∈ range (n + 1), i ^ k = (n + 1) ^ k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)]
    simpa [ErdosMoser.powerSum, Nat.zero_pow hk] using hs
  have hd : n ∣ ∑ i ∈ range (n + 1), (i ^ k + (n - i) ^ k) := by
    apply dvd_sum
    intro i hi
    simpa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))] using
      Odd.nat_add_dvd_pow_add_pow i (n - i) ho
  have href := sum_range_reflect (fun i => i ^ k) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [sum_add_distrib, href, hsum, ← two_mul] at hd
  have hcop : n.Coprime ((n + 1) ^ k) := (show n.Coprime (n + 1) by simp).pow_right k
  have hn : n ≤ 2 := Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_right hd)
  interval_cases n <;> simp [sum_range_succ, Nat.zero_pow hk] at hsum
  · have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    omega
  · refine ⟨?_, rfl⟩
    by_contra h
    have hpow : 2 ^ (k - 1) < 3 ^ (k - 1) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    rw [show k = k - 1 + 1 by omega, pow_succ, pow_succ] at hsum
    omega
end BaselinePR
example : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := _root_.BaselinePR.OMA.solution
#print axioms BaselinePR.OMA.solution
