/-
Copyright 2026 WZMStudio. Licensed under the Apache License, Version 2.0.
Classical two-prime abundancy bound, independently formalized for this project.
The odd perfect number conjecture is not proved here.
-/
import FormalConjectures.Wikipedia.PerfectNumbers

/-! A uniform quantitative deficiency bound for two odd prime bases. -/

namespace PerfectNumbers.TwoPrimeFactors

open Finset

/-- A finite geometric sum stays strictly below its limiting abundancy bound. -/
private lemma geometric_bound (c p a : ℕ) (hc : 1 ≤ c) (hcp : c ≤ p) :
    (c - 1) * (∑ i ∈ range (a + 1), p ^ i) < c * p ^ a := by
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [geom_sum_succ, pow_succ]
    have hstep := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
    have hcancel : c - 1 + 1 = c := Nat.sub_add_cancel hc
    nlinarith

private lemma prime_power_bound (c p a : ℕ) (hp : p.Prime)
    (hc : 1 ≤ c) (hcp : c ≤ p) :
    (c - 1) * (∑ d ∈ (p ^ a).divisors, d) < c * p ^ a := by
  rw [Nat.sum_divisors_prime_pow hp]
  exact geometric_bound c p a hc hcp

private lemma ordered_bound (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hne : p ≠ q) :
    8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b) := by
  have hc : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hp hq).2 hne).pow _ _
  rw [hc.sum_divisors_mul]
  have h := Nat.mul_lt_mul_of_lt_of_lt
    (prime_power_bound 3 p a hp (by omega) hp3)
    (prime_power_bound 5 q b hq (by omega) hq5)
  norm_num only [Nat.reduceSub] at h
  nlinarith only [h]

/-- Uniform strict bound for any two odd prime bases, including equal bases and zero exponents. -/
theorem abundancy_bound (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) :
    8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k, hk⟩ := hop; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; obtain ⟨k, hk⟩ := hoq; omega
  by_cases heq : p = q
  · subst q
    rw [← pow_add]
    have h := prime_power_bound 3 p (a + b) hp (by omega) hp3
    norm_num only [Nat.reduceSub] at h
    omega
  · by_cases hq5 : 5 ≤ q
    · exact ordered_bound p q a b hp hq hp3 hq5 heq
    · have hp5 : 5 ≤ p := by
        obtain ⟨i, hi⟩ := hop
        obtain ⟨j, hj⟩ := hoq
        omega
      simpa [mul_comm] using ordered_bound q p b a hq hp hq3 hp5 (Ne.symm heq)

/-- In particular, a product of powers of at most two odd primes is never perfect. -/
theorem not_perfect (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) : ¬ Nat.Perfect (p ^ a * q ^ b) := by
  intro hperf
  have h := abundancy_bound p q a b hp hq hop hoq
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf] at h
  omega

end PerfectNumbers.TwoPrimeFactors

example : (type_of% @_root_.PerfectNumbers.odd_perfect_number_conjecture) =
    (∀ n : ℕ, Nat.Perfect n → Even n) := rfl
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.abundancy_bound
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    ¬ Nat.Perfect (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.not_perfect
#print axioms PerfectNumbers.TwoPrimeFactors.abundancy_bound
#print axioms PerfectNumbers.TwoPrimeFactors.not_perfect
