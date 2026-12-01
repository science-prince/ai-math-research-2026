import FormalConjectures.Wikipedia.ErdosMoser

/- Independently written odd-exponent pairing proof, 2026-12-01.
   This does not use the conjecture's proof term. -/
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
    exact_mod_cast h
  have hmcast : (m : ZMod (m + 1)) = -1 := by
    have hz := ZMod.natCast_self (m + 1)
    push_cast at hz
    linear_combination hz
  rw [sum_Ico_succ_top (by omega), he, hmcast, hk.neg_one_pow] at hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hp

/-- The original Erdős–Moser equation has only the trivial solution when k is odd. -/
theorem classification (k m : ℕ) (hk : Odd k) (hm : 0 < m)
    (h : ErdosMoser.powerSum k m = m ^ k) : k = 1 ∧ m = 3 := by
  have hd : m + 1 ∣ 4 := by
    simpa using coefficient_divisor k m 1 hk (by simpa using h)
  have hb : m ≤ 3 := by have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega
  have hkpos : 0 < k := hk.pos
  interval_cases m
  · omega
  · simpa [ErdosMoser.powerSum] using h
  · have hh : 1 = 2 ^ k := by simpa [ErdosMoser.powerSum, Ico_succ_singleton] using h
    have hge : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    omega
  · have hh : 1 + 2 ^ k = 3 ^ k := by norm_num [ErdosMoser.powerSum, sum_Ico_succ_top] at h ⊢; exact h
    have hg : ∀ n : ℕ, 2 ≤ n → 1 + 2 ^ n < 3 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ, pow_succ]
        nlinarith [Nat.one_le_pow n 2 (by decide)]
    have : k = 1 := by
      by_contra hn
      have := hg k (by omega)
      omega
    exact ⟨this, rfl⟩

end ErdosMoser.OddExponent

#print axioms ErdosMoser.OddExponent.paired_sum
#print axioms ErdosMoser.OddExponent.coefficient_divisor
#print axioms ErdosMoser.OddExponent.classification
