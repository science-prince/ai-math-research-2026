/-
Same-target comparison artifact, Apache-2.0.
sum_divisors_prime_pow_bound and sum_divisors_prime_pow_lt are copied verbatim
from the current-main proof credited to @sukhman31, commit
8fdda7356db0e103319dec0f73c5d97ad98b79f7.
The adapter and identical common target code are by WZMStudio.
-/
import FormalConjectures.Wikipedia.PerfectNumbers
/-! Called helper closure for the same numerical target, with no extra factor-count branches. -/
namespace PerfectNumbers.TwoPrimeFactors.Baseline
open Finset

private lemma sum_divisors_prime_pow_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * (∑ d ∈ (p ^ k).divisors, d) + 1 = p ^ (k + 1) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hstep : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      calc
        (p - 1) * p ^ (k + 1) + p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [Nat.sub_add_cancel hp1]
        _ = p ^ (k + 1 + 1) := by ring
    omega

private lemma sum_divisors_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * (∑ d ∈ (p ^ k).divisors, d) < p * p ^ k := by
  have h := sum_divisors_prime_pow_bound hp k
  rw [pow_succ'] at h
  omega


private lemma prime_power_bound (c p a : ℕ) (hp : p.Prime)
    (hc : 2 ≤ c) (hcp : c ≤ p) :
    (c - 1) * (∑ d ∈ (p ^ a).divisors, d) < c * p ^ a := by
  have h := sum_divisors_prime_pow_lt hp a
  have hle : p ^ a ≤ ∑ d ∈ (p ^ a).divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self (p ^ a) (pow_ne_zero a hp.ne_zero))
  have hd : c - 1 + (p - c) = p - 1 := by omega
  have hl : (c - 1) * (∑ d ∈ (p ^ a).divisors, d) + (p - c) * p ^ a ≤
      (p - 1) * (∑ d ∈ (p ^ a).divisors, d) := by
    calc
      _ ≤ (c - 1) * (∑ d ∈ (p ^ a).divisors, d) +
          (p - c) * (∑ d ∈ (p ^ a).divisors, d) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (p - c) hle) _
      _ = _ := by rw [← add_mul, hd]
  have hr : p * p ^ a = c * p ^ a + (p - c) * p ^ a := by
    rw [← add_mul, show c + (p - c) = p by omega]
  have hlt := lt_of_le_of_lt hl h
  rw [hr] at hlt
  omega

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

end PerfectNumbers.TwoPrimeFactors.Baseline

example : (type_of% @_root_.PerfectNumbers.odd_perfect_number_conjecture) =
    (∀ n : ℕ, Nat.Perfect n → Even n) := rfl
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.Baseline.abundancy_bound
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    ¬ Nat.Perfect (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.Baseline.not_perfect
#print axioms PerfectNumbers.TwoPrimeFactors.Baseline.abundancy_bound
#print axioms PerfectNumbers.TwoPrimeFactors.Baseline.not_perfect
