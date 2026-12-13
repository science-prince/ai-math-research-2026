import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
/- Independent supplement by @science-prince. The definition of f is from
   statement mse-158293 by @SulkBash, and the four lemmas below on dyadic shifts
   and parity are from reduction R1 by @perturbedmuffin. The centered-moment
   identities use only these definitions, not a solution to any open problem. -/
namespace OMA.S_mse_158293
def f (m : ℕ) : ℕ :=
  if m % 4 = 0 then 6 * (m / 4) + 1
  else if m % 4 = 1 then 6 * (m / 4) + 2
  else if m % 4 = 2 then 6 * (m / 4) + 3
  else 6 * (m / 4) + 5

end OMA.S_mse_158293
namespace OMA.DyadicMoments
open OMA.S_mse_158293 Finset
open scoped Classical
lemma shift_four (x t : ℕ) : f (x + 4 * t) = f x + 6 * t := by
  unfold f
  split_ifs <;> omega

lemma iterate_dyadic_shift (k x t : ℕ) :
    f^[k] (x + 2 ^ (k + 1) * t) = f^[k] x + 2 * 3 ^ k * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1 + 1) * t = 2 ^ (k + 1) * (2 * t) by rw [pow_succ]; ring]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [show 2 * 3 ^ k * (2 * t) = 4 * (3 ^ k * t) by ring, shift_four, pow_succ 3 k]
    ring

lemma parity_lift {i k : ℕ} (hi : i ≤ k) (x : ℕ) :
    f^[i] (x + 2 ^ (k + 1)) % 2 = f^[i] x % 2 := by
  have h := iterate_dyadic_shift i x (2 ^ (k - i))
  rw [← pow_add, show i + 1 + (k - i) = k + 1 by omega] at h
  rw [h, Nat.mul_assoc]
  omega

lemma parity_next (x : ℕ) : f x % 2 = if x % 4 = 1 then 0 else 1 := by
  unfold f
  split_ifs <;> omega

noncomputable def X (n r : ℕ) : ℝ := if Odd (f^[n] r) then 1 else 0
noncomputable def S (n r : ℕ) : ℝ := ∑ i ∈ range n, (X i r - 2/3)
noncomputable def H (n r : ℕ) : ℝ := 3*X n r - 2

noncomputable def F (n r : ℕ) : ℝ := 9*S n r*H n r + 2 + (4+3*n)*H n r
noncomputable def G (n r : ℕ) : ℝ := 27*S n r^2 - (2*n+3)*(1+2*H n r)

lemma pair (n r : ℕ) :
    H (n+1) r + H (n+1) (2^(n+1)+r) = -H n r ∧
    F (n+1) r + F (n+1) (2^(n+1)+r) = -F n r ∧
    G (n+1) r + G (n+1) (2^(n+1)+r) = 2*G n r + 4*F n r := by
  have hs := iterate_dyadic_shift n r 1
  rw [mul_one, mul_one] at hs
  have h3 : 3^n % 2 = 1 := by simp [Nat.pow_mod]
  have hS : S (n+1) (2^(n+1)+r) = S (n+1) r := by
    exact sum_congr rfl fun j hj => by
      have h : j ≤ n := by have := mem_range.mp hj; omega
      simp only [X,Nat.odd_iff,add_comm (2^(n+1)),parity_lift h]
  unfold G F H
  rw [hS, show S (n+1) r = S n r + (X n r - 2/3) by exact sum_range_succ _ _]
  rw [add_comm (2^(n+1)) r]
  simp only [X, Function.iterate_succ_apply', hs,Nat.odd_iff,parity_next, Nat.cast_add, Nat.cast_one]
  generalize f^[n] r = y
  generalize 3^n = z at h3 ⊢
  split_ifs <;> first | (exfalso; omega) | (refine ⟨?_,?_,?_⟩ <;> ring)

theorem totals (n : ℕ) :
    (∑ r ∈ range (2^(n+1)), H n r) = -(-1)^n ∧
    (∑ r ∈ range (2^(n+1)), F n r) = 0 ∧
    (∑ r ∈ range (2^(n+1)), G n r) = 0 := by
  induction n with
  | zero => norm_num [sum_range_succ,F,G,H,S,X,Nat.odd_iff]
  | succ n ih =>
    rw [show 2^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; omega]
    simp only [sum_range_add, ← sum_add_distrib]
    refine ⟨?_,?_,?_⟩
    · rw [sum_congr rfl (fun r _ => (pair n r).1), sum_neg_distrib, ih.1, pow_succ]
      ring
    · rw [sum_congr rfl (fun r _ => (pair n r).2.1), sum_neg_distrib, ih.2.1,neg_zero]
    · rw [sum_congr rfl (fun r _ => (pair n r).2.2), sum_add_distrib, ← mul_sum, ← mul_sum,
        ih.2.2, ih.2.1]; ring

/-- Exact unnormalized second moment of the centered parity count,
    over a full residue block of seeds. No fixed-orbit claim. -/
theorem exact_second_moment (n : ℕ) :
    27*(∑ r ∈ range (2^(n+1)), S n r ^ 2) =
      (2*(n:ℝ)+3)*(2^(n+1) - 2*(-1)^n) := by
  obtain ⟨a,_,b⟩ := totals n
  unfold G at b
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, a, sum_const,card_range,nsmul_eq_mul] at b
  push_cast at b
  linarith

end OMA.DyadicMoments
#print axioms OMA.DyadicMoments.exact_second_moment
