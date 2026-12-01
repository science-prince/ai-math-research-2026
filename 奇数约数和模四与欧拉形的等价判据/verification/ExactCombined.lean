/-
Copyright 2026 WZMStudio. Released under Apache-2.0.
Independent formalization of a classical divisor-sum criterion.
The original odd-perfect-number conjecture is not proved here.
-/
import FormalConjectures.Wikipedia.PerfectNumbers

/-! A complete divisor-sum criterion for Euler shape among odd integers. -/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace PerfectNumbers.EulerSigma

/-- The Euler shape, including the essential coprimality condition. -/
def EulerShape (n : ℕ) : Prop :=
  ∃ p m a : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ ¬p ∣ m ∧ n = p ^ a * m ^ 2

private lemma sigma_prime_one (p a : ℕ) (hp : p.Prime) (h : p % 4 = 1) :
    σ 1 (p ^ a) % 4 = (a + 1) % 4 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 4).mp
  have hpz : (p : ZMod 4) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 4).mpr h
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  simp [hpz]

private lemma sigma_prime_three (p a : ℕ) (hp : p.Prime) (h : p % 4 = 3) :
    σ 1 (p ^ a) % 4 = if Even (a + 1) then 0 else 1 := by
  have hpz : (p : ZMod 4) = -1 := by
    have := (ZMod.natCast_eq_natCast_iff' p 3 4).mpr h
    norm_num at this ⊢
    exact this
  have hz : (σ 1 (p ^ a) : ZMod 4) = if Even (a + 1) then 0 else 1 := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    simpa [hpz] using (neg_one_geom_sum (R := ZMod 4) (n := a + 1))
  have := congrArg ZMod.val hz
  split_ifs at this ⊢ <;> norm_num at this ⊢ <;> exact this

private lemma prime_power_criteria (p a : ℕ) (hp : p.Prime) (ho : Odd p) :
    (Odd (σ 1 (p ^ a)) ↔ Even a) ∧
    (σ 1 (p ^ a) % 4 = 2 ↔ p % 4 = 1 ∧ a % 4 = 1) := by
  have hop := Nat.odd_iff.mp ho
  have cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases cases with h | h
  · have hs := sigma_prime_one p a hp h
    simp only [Nat.odd_iff, Nat.even_iff]
    constructor <;> omega
  · have hs := sigma_prime_three p a hp h
    simp only [Nat.even_iff] at hs
    split_ifs at hs <;> simp only [Nat.odd_iff, Nat.even_iff] <;> constructor <;> omega

private lemma mul_mod_four_two (a b : ℕ) :
    (a * b) % 4 = 2 ↔ (a % 4 = 2 ∧ Odd b) ∨ (Odd a ∧ b % 4 = 2) := by
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  simp only [Nat.odd_iff]
  interval_cases h : a % 4 <;> interval_cases k : b % 4 <;> norm_num at * <;> omega

private lemma forward (n : ℕ) (hn : Odd n) :
    (Odd (σ 1 n) → ∃ m, n = m ^ 2) ∧ (σ 1 n % 4 = 2 → EulerShape n) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at hn
  | one =>
    constructor
    · exact fun _ => ⟨1, by norm_num⟩
    · norm_num [sigma_one]
  | prime_pow_mul b p a hp hpb ha ih =>
    have hb : Odd b := (Nat.odd_mul.mp hn).2
    have hpp : Odd (p ^ a) := (Nat.odd_mul.mp hn).1
    have hpodd : Odd p := hpp.of_dvd_nat (dvd_pow_self p ha.ne')
    have hc : Nat.Coprime (p ^ a) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left a
    have hm := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    have crit := prime_power_criteria p a hp hpodd
    obtain ⟨ihodd, ihtwo⟩ := ih hb
    constructor
    · intro h
      rw [hm] at h
      obtain ⟨haodd, hbodd⟩ := Nat.odd_mul.mp h
      obtain ⟨k, hk⟩ := crit.1.mp haodd
      obtain ⟨m, rfl⟩ := ihodd hbodd
      refine ⟨p ^ k * m, ?_⟩
      rw [hk, pow_add]
      ring
    · intro h
      rw [hm] at h
      rcases (mul_mod_four_two _ _).mp h with ⟨hpa, hbodd⟩ | ⟨hpa, hbtwo⟩
      · obtain ⟨hp4, ha4⟩ := crit.2.mp hpa
        obtain ⟨m, hm⟩ := ihodd hbodd
        refine ⟨p, m, a, hp, hp4, ha4, ?_, by rw [hm]⟩
        intro hpm
        exact hpb (hm ▸ dvd_pow hpm (by decide : 2 ≠ 0))
      · obtain ⟨k, hk⟩ := crit.1.mp hpa
        obtain ⟨q, m, e, hq, hq4, he4, hqm, hbform⟩ := ihtwo hbtwo
        have hqb : q ∣ b := hbform ▸ dvd_mul_of_dvd_left (dvd_pow_self q (by omega : e ≠ 0)) _
        have hqp : ¬ q ∣ p := by
          intro h
          have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          exact hpb (heq ▸ hqb)
        refine ⟨q, p ^ k * m, e, hq, hq4, he4, ?_, ?_⟩
        · intro hd
          rcases hq.dvd_mul.mp hd with hd | hd
          · exact hqp (hq.dvd_of_dvd_pow hd)
          · exact hqm hd
        · rw [hbform, hk, pow_add]
          ring

/-- Odd squares have odd divisor sums. -/
theorem sigma_square_odd (m : ℕ) (hm : Odd m) : Odd (σ 1 (m ^ 2)) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at hm
  | one => simp
  | prime_pow_mul b p a hp hpb ha ih =>
    have hb : Odd b := (Nat.odd_mul.mp hm).2
    have hpodd : Odd p := ((Nat.odd_mul.mp hm).1).of_dvd_nat (dvd_pow_self p ha.ne')
    have hc : Nat.Coprime (p ^ (a * 2)) (b ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr hpb).pow_left (a * 2)).pow_right 2
    rw [mul_pow, ← pow_mul, isMultiplicative_sigma.map_mul_of_coprime hc]
    exact ((prime_power_criteria p (a * 2) hp hpodd).1.mpr ⟨a, by omega⟩).mul (ih hb)

/-- Complete parity criterion for odd integers. -/
theorem sigma_odd_iff_square (n : ℕ) (hn : Odd n) :
    Odd (σ 1 n) ↔ ∃ m, n = m ^ 2 := by
  refine ⟨(forward n hn).1, ?_⟩
  rintro ⟨m, rfl⟩
  exact sigma_square_odd m (hn.of_dvd_nat (dvd_pow_self m (by decide : 2 ≠ 0)))

/-- For every odd integer, the divisor sum is 2 modulo 4 exactly in Euler shape. -/
theorem sigma_mod_four_iff (n : ℕ) (hn : Odd n) :
    σ 1 n % 4 = 2 ↔ EulerShape n := by
  refine ⟨(forward n hn).2, ?_⟩
  rintro ⟨p, m, a, hp, hp4, ha4, hpm, rfl⟩
  have hm : Odd m := ((Nat.odd_mul.mp hn).2).of_dvd_nat (dvd_pow_self m (by decide : 2 ≠ 0))
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime (p ^ a) (m ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hpm).pow_left a).pow_right 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact (mul_mod_four_two _ _).mpr (Or.inl ⟨(prime_power_criteria p a hp hpodd).2.mpr ⟨hp4, ha4⟩,
    sigma_square_odd m hm⟩)

/-- Recover the exact existing Euler-form statement without invoking its proof. -/
theorem original_euler_form :
    type_of% @_root_.PerfectNumbers.odd_perfect_number.euler_form := by
  intro n hn hp
  have hs : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  have hmod : σ 1 n % 4 = 2 := by
    rw [hs]
    have := Nat.odd_iff.mp hn
    omega
  obtain ⟨p, m, a, hprime, hp4, ha4, hpm, heq⟩ := (sigma_mod_four_iff n hn).mp hmod
  refine ⟨p, m, a, hprime, ?_, ?_, hpm, heq⟩
  · exact (Int.natCast_modEq_iff (a := p) (b := 1) (n := 4)).mpr hp4
  · exact (Int.natCast_modEq_iff (a := a) (b := 1) (n := 4)).mpr ha4

end PerfectNumbers.EulerSigma

#print axioms PerfectNumbers.EulerSigma.sigma_mod_four_iff
#print axioms PerfectNumbers.EulerSigma.sigma_odd_iff_square
#print axioms PerfectNumbers.EulerSigma.sigma_square_odd
#print axioms PerfectNumbers.EulerSigma.original_euler_form


/-! Expanded root guards. The original open conjecture is checked only for its type. -/
open scoped ArithmeticFunction.sigma

-- Check the imported original conjecture's type without calling the conjecture.
example : (type_of% @_root_.PerfectNumbers.odd_perfect_number_conjecture) =
    (∀ n : ℕ, Nat.Perfect n → Even n) := rfl

-- EulerShape must include primality, both congruences, nondivisibility and the equation.
example (n : ℕ) : _root_.PerfectNumbers.EulerSigma.EulerShape n ↔
    ∃ p m a : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧
      ¬p ∣ m ∧ n = p ^ a * m ^ 2 := Iff.rfl

example (n : ℕ) (hn : Odd n) :
    (∑ d ∈ Nat.divisors n, d) % 4 = 2 ↔
      ∃ p m a : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧
        ¬p ∣ m ∧ n = p ^ a * m ^ 2 := by
  simpa only [ArithmeticFunction.sigma_one_apply,
    _root_.PerfectNumbers.EulerSigma.EulerShape] using
      _root_.PerfectNumbers.EulerSigma.sigma_mod_four_iff n hn

example (n : ℕ) (hn : Odd n) :
    Odd (∑ d ∈ Nat.divisors n, d) ↔ ∃ m : ℕ, n = m ^ 2 := by
  simpa only [ArithmeticFunction.sigma_one_apply] using
    _root_.PerfectNumbers.EulerSigma.sigma_odd_iff_square n hn

example : type_of% @_root_.PerfectNumbers.odd_perfect_number.euler_form :=
  _root_.PerfectNumbers.EulerSigma.original_euler_form

-- Fully expanded exact statement, also guarding the imported integer congruences.
example (n : ℕ) (hn : Odd n) (hp : Nat.Perfect n) :
    ∃ p m a : ℕ, Nat.Prime p ∧ (p : ℤ) ≡ 1 [ZMOD 4] ∧
      (a : ℤ) ≡ 1 [ZMOD 4] ∧ ¬p ∣ m ∧ n = p ^ a * m ^ 2 :=
  _root_.PerfectNumbers.EulerSigma.original_euler_form n hn hp

#print axioms _root_.PerfectNumbers.EulerSigma.EulerShape
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_mod_four_iff
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_odd_iff_square
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_square_odd
#print axioms _root_.PerfectNumbers.EulerSigma.original_euler_form
