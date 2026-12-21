import OMAReductions.R_mse_3286093_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Reduction of `mse-3286093.R1.H2`: Tight Exponential Approximation & Coprime / Shared-Prime Split

From `L a b = L m n` with `b = Nat.log a (m ^ n) + 1` and `2 ≤ a < m < n`, we prove
unconditionally:
1. `m ^ n < a ^ b` (from `Nat.lt_pow_succ_log_self`),
2. `b ^ a < n ^ m` and `a ^ b - m ^ n < n ^ m` (the tight Baker-type approximation inequality),
3. Whenever a prime `p` divides both `a` and `m`, `p ^ min b n ∣ (n ^ m - b ^ a)`.

We then split `H2` cleanly into coprime bases (`H1`: `Nat.Coprime a m`) and shared-prime
bases (`H2`: `∃ p, p.Prime ∧ p ∣ a ∧ p ∣ m`), each carrying the proven bounds.
-/

namespace OMA.R_mse_3286093_R1_H2_R1

open OMA.S_mse_3286093 OMA.R_mse_3286093_R1

private lemma tight_bounds {a m n : ℕ} (ha : 2 ≤ a)
    (heq : L a (Nat.log a (m ^ n) + 1) = L m n) :
    m ^ n < a ^ (Nat.log a (m ^ n) + 1) ∧
    (Nat.log a (m ^ n) + 1) ^ a < n ^ m ∧
    a ^ (Nat.log a (m ^ n) + 1) - m ^ n < n ^ m := by
  set b := Nat.log a (m ^ n) + 1
  have hlt : m ^ n < a ^ b := Nat.lt_pow_succ_log_self (by omega) (m ^ n)
  have hL : a ^ b + b ^ a = m ^ n + n ^ m := heq
  have hba_pos : 0 < b ^ a := Nat.pow_pos (by omega)
  refine ⟨hlt, by omega, by omega⟩

private lemma shared_prime_dvd_diff {a b m n p : ℕ}
    (hpa : p ∣ a) (hpm : p ∣ m) (heq : L a b = L m n) (hlt : m ^ n < a ^ b) :
    p ^ min b n ∣ n ^ m - b ^ a := by
  have hL : a ^ b + b ^ a = m ^ n + n ^ m := heq
  have hdiff : n ^ m - b ^ a = a ^ b - m ^ n := by omega
  rw [hdiff]
  have hd1 : p ^ min b n ∣ a ^ b :=
    dvd_trans (Nat.pow_dvd_pow p (min_le_left b n)) (pow_dvd_pow_of_dvd hpa b)
  have hd2 : p ^ min b n ∣ m ^ n :=
    dvd_trans (Nat.pow_dvd_pow p (min_le_right b n)) (pow_dvd_pow_of_dvd hpm n)
  exact Nat.dvd_sub hd1 hd2

/-- Coprime bases (`Nat.Coprime a m`) carrying the proven tight exponential approximation bounds. -/
def H1 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m < n →
    Nat.Coprime a m →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    m ^ n < a ^ (Nat.log a (m ^ n) + 1) →
    (Nat.log a (m ^ n) + 1) ^ a < n ^ m →
    a ^ (Nat.log a (m ^ n) + 1) - m ^ n < n ^ m →
    L a (Nat.log a (m ^ n) + 1) ≠ L m n

/-- Shared prime factor (`p ∣ a ∧ p ∣ m`) carrying both the tight exponential approximation
bounds and the `p`-adic divisibility constraint `p ^ min b n ∣ (n ^ m - b ^ a)`. -/
def H2 : Prop :=
  ∀ a m n p : ℕ, 2 ≤ a → a < m → m < n →
    p.Prime → p ∣ a → p ∣ m →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    m ^ n < a ^ (Nat.log a (m ^ n) + 1) →
    (Nat.log a (m ^ n) + 1) ^ a < n ^ m →
    a ^ (Nat.log a (m ^ n) + 1) - m ^ n < n ^ m →
    p ^ min (Nat.log a (m ^ n) + 1) n ∣ n ^ m - (Nat.log a (m ^ n) + 1) ^ a →
    L a (Nat.log a (m ^ n) + 1) ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R1.H2 := by
  intro h1 h2 a m n ha ham hmn hind heq
  obtain ⟨hlt, hba, hgap⟩ := tight_bounds ha heq
  by_cases hcop : Nat.Coprime a m
  · exact h1 a m n ha ham hmn hcop hind hlt hba hgap heq
  · have hne1 : Nat.gcd a m ≠ 1 := hcop
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a m)
    have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right a m)
    have hdvd := shared_prime_dvd_diff hpa hpm heq hlt
    exact h2 a m n p ha ham hmn hp hpa hpm hind hlt hba hgap hdvd heq

end OMA.R_mse_3286093_R1_H2_R1
