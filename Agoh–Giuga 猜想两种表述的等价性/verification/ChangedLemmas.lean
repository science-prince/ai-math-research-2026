import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
open Finset
namespace Topic9ChangedLemmas
abbrev powerSum (n : ℕ) : ℕ := ∑ j ∈ Ioo 0 n, j ^ (n - 1)
lemma squarefree_bernoulli_den (j : ℕ) : Squarefree (bernoulli j).den := by
  rcases eq_or_ne j 1 with rfl | hj
  · norm_num [bernoulli_one]
    exact Nat.squarefree_two
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | hk
  · rw [show j = 2 * k by omega]
    let s := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k
    have hp (p) (h : p ∈ s) : p.Prime := (mem_filter.mp h).2.1
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ s, (1 : ℚ) / p at hz
    have hsf : Squarefree (∏ p ∈ s, p) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp' q hq' hne =>
          Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne))
        (fun p h => (hp p h).squarefree)
    apply hsf.squarefree_of_dvd
    rw [← sub_eq_of_eq_add hz, Rat.intCast_sub_den]
    refine (Rat.den_sum_dvd_prod_den s _).trans
      (prod_dvd_prod_of_dvd _ _ fun p h => ?_)
    simp [(hp p h).ne_zero]
  · simp [bernoulli_eq_zero_of_odd hk (by have := hk.pos; omega)]


lemma power_sum_div_sub_bernoulli {k : ℕ} (hk : 0 < k) :
    (powerSum (k + 1) : ℚ) / (k + 1) - bernoulli k =
      ∑ i ∈ range k, bernoulli i * ((k + 1).choose i : ℚ) * (k + 1 : ℚ) ^ (k - 1 - i) := by
  have hcast : (powerSum (k + 1) : ℚ) = ∑ j ∈ range (k + 1), (j : ℚ) ^ k := by
    simp [powerSum, ← Finset.Ico_succ_left_eq_Ioo, Finset.sum_range_eq_add_Ico, hk.ne']
  have hkq : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [hcast, sum_range_pow, sum_div, sum_range_succ]
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one,
    Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hkq, add_sub_cancel_right]
  refine sum_congr rfl fun i hi => ?_
  have hil := mem_range.mp hi
  rw [show k + 1 - i = (k - 1 - i) + 1 + 1 by omega, pow_succ, pow_succ]
  field_simp [hkq]


lemma even_power_sum_exclusion {n : ℕ} (hn : 2 < n) (hk : Odd (n - 1)) :
    ¬ n ∣ 1 + powerSum n := by
  let s : ZMod n := ∑ j ∈ Ico 1 n, (j : ZMod n) ^ (n - 1)
  have hs : s = -s := by
    calc
      s = ∑ j ∈ Ico 1 n, ((n - j : ℕ) : ZMod n) ^ (n - 1) := by
        simpa [s] using (sum_Ico_reflect (fun j => (j : ZMod n) ^ (n - 1))
          1 (m := n) (n := n) (by omega)).symm
      _ = -s := by
        change _ = -(∑ j ∈ Ico 1 n, (j : ZMod n) ^ (n - 1))
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [Nat.cast_sub (mem_Ico.mp hj).2.le, ZMod.natCast_self, zero_sub, hk.neg_pow]
  intro hd
  have hz : (1 : ZMod n) + s = 0 := by
    simpa [s, powerSum, ← Finset.Ico_succ_left_eq_Ioo] using
      (ZMod.natCast_eq_zero_iff (1 + powerSum n) n).mpr hd
  have hn2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp
    (by linear_combination 2 * hz - hs)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) hn) hn2

-- In odd length, the lower-degree terms have a denominator coprime to the length.

end Topic9ChangedLemmas
