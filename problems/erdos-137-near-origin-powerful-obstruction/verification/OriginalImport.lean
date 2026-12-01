/-
Copyright 2026 WZMStudio (GitHub: science-prince).
Licensed under the Apache License, Version 2.0.

An independent formalization of an elementary consequence of Bertrand's
postulate. This does not solve Erdős Problem 137.
-/
import FormalConjectures.ErdosProblems.«137»

open Finset

namespace Erdos137.NearOrigin

/-- If the offset does not exceed the length, a prime in the upper half
of the interval occurs with multiplicity exactly one in the product. -/
theorem prime_multiplicity_one (n k : ℕ) (hk : 2 ≤ k) (hnk : n ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (n + k) / 2 < p ∧ p ≤ n + k ∧
      (∏ x ∈ Ioc n (n + k), x).factorization p = 1 := by
  obtain ⟨p, hp, hlow, hupp⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((n + k) / 2) (by omega)
  have hnp : n < p := by omega
  have hpM : p ≤ n + k := by omega
  have hMp : n + k < 2 * p := by omega
  have hmem : p ∈ Ioc n (n + k) := mem_Ioc.mpr ⟨hnp, hpM⟩
  refine ⟨p, hp, hlow, hpM, ?_⟩
  rw [Nat.factorization_prod_apply (fun x hx => by
    have := (mem_Ioc.mp hx).1
    omega)]
  rw [sum_eq_single p]
  · exact hp.factorization_self
  · intro x hx hxp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨a, ha⟩ := hd
    have hxb := mem_Ioc.mp hx
    have ha0 : 0 < a := by
      by_contra h
      have : a = 0 := by omega
      simp_all
    have ha2 : a < 2 := by nlinarith
    have : a = 1 := by omega
    simp_all
  · exact fun h => (h hmem).elim

/-- The entire region `n ≤ k`, `k ≥ 2` is excluded from powerful products. -/
theorem not_powerful (n k : ℕ) (hk : 2 ≤ k) (hnk : n ≤ k) :
    ¬ (∏ x ∈ Ioc n (n + k), x).Powerful := by
  obtain ⟨p, hp, _, _, hfac⟩ := prime_multiplicity_one n k hk hnk
  have hprod : (∏ x ∈ Ioc n (n + k), x) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have := (mem_Ioc.mp hx).1
    omega
  have hd : p ∣ ∏ x ∈ Ioc n (n + k), x :=
    (hp.dvd_iff_one_le_factorization hprod).mpr (by omega)
  intro hfull
  have hsq := hfull p (Nat.mem_primeFactors.mpr ⟨hp, hd, hprod⟩)
  have := (hp.pow_dvd_iff_le_factorization hprod).mp hsq
  omega

/-- A necessary condition for any hypothetical example in Erdős 137. -/
theorem offset_gt_length (n k : ℕ) (hk : 2 ≤ k)
    (h : (∏ x ∈ Ioc n (n + k), x).Powerful) : k < n := by
  by_contra hn
  exact not_powerful n k hk (by omega) h

/-- Restricting the original existential question to `n > k` loses no examples.
Only the type of the original conjecture is used here, never its proof. -/
theorem problem_iff_far_from_origin :
    (type_of% @_root_.Erdos137.erdos_137) ↔
      ∃ k ≥ 3, ∃ n > k, (∏ x ∈ Ioc n (n + k), x).Powerful := by
  constructor
  · rintro ⟨k, hk, n, h⟩
    exact ⟨k, hk, n, offset_gt_length n k (by omega) h, h⟩
  · rintro ⟨k, hk, n, _, h⟩
    exact ⟨k, hk, n, h⟩

end Erdos137.NearOrigin

example (n k : ℕ) (hk : 2 ≤ k) (hnk : n ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (n + k) / 2 < p ∧ p ≤ n + k ∧
      (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = 1 :=
  _root_.Erdos137.NearOrigin.prime_multiplicity_one n k hk hnk
example : (type_of% @_root_.Erdos137.erdos_137) ↔
    ∃ k ≥ 3, ∃ n > k, (∏ x ∈ Finset.Ioc n (n + k), x).Powerful :=
  _root_.Erdos137.NearOrigin.problem_iff_far_from_origin

#print axioms Erdos137.NearOrigin.prime_multiplicity_one

#print axioms Erdos137.NearOrigin.not_powerful

#print axioms Erdos137.NearOrigin.offset_gt_length

#print axioms Erdos137.NearOrigin.problem_iff_far_from_origin
