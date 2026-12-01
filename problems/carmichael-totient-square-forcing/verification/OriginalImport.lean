/-
Copyright 2026 WZMStudio.
Licensed under the Apache License, Version 2.0.

An independent formalization of a classical necessary condition for a
counterexample to Carmichael's totient conjecture. The conjecture remains open.
-/
import FormalConjectures.Wikipedia.CarmichaelTotient

/-! A direct prime-square forcing proof for Carmichael totient counterexamples. -/

namespace CarmichaelTotient.Counterexample

private theorem totient_mul_of_dvd {a b : ℕ} (ha : 0 < a) (hab : a ∣ b) :
    Nat.totient (a * b) = a * Nat.totient b := by
  have h := Nat.totient_gcd_mul_totient_mul a b
  rw [Nat.gcd_eq_left hab, mul_assoc] at h
  simpa [(Nat.totient_pos.2 ha).ne', mul_comm] using h

/-- Any prime whose predecessor squared divides a totient counterexample
must itself divide that counterexample at least twice. -/
theorem prime_square_forcing {n p : ℕ} (hn : 0 < n)
    (hunique : ¬ CarmichaelTotientFor n) (hp : Nat.Prime p)
    (hsquare : (p - 1) ^ 2 ∣ n) : p ^ 2 ∣ n := by
  have ha : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have unique : ∀ m, Nat.totient m = Nat.totient n → m = n := by
    intro m hm
    by_contra hne
    exact hunique ⟨m, hne, hm⟩
  have hpred : p - 1 ∣ n := dvd_trans (by exact dvd_pow_self (p - 1) (by decide)) hsquare
  by_cases hpn : p ∣ n
  · obtain ⟨k, rfl⟩ := hpn
    by_contra hpp
    have hpk : ¬ p ∣ k := by
      intro hk
      apply hpp
      simpa [pow_two] using Nat.mul_dvd_mul_left p hk
    have hkpos : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      simp [this] at hn
    have hpredk : p - 1 ∣ k := by
      exact ((Nat.coprime_self_sub_left hp.pos).2 (Nat.coprime_one_left p)).dvd_of_dvd_mul_left hpred
    have heq : Nat.totient ((p - 1) * k) = Nat.totient (p * k) := by
      rw [totient_mul_of_dvd ha hpredk, Nat.totient_mul_of_prime_of_not_dvd hp hpk]
    have hm := unique ((p - 1) * k) heq
    have : p - 1 = p := Nat.eq_of_mul_eq_mul_right hkpos hm
    omega
  · obtain ⟨k, hk⟩ := hsquare
    have hform : n = (p - 1) * ((p - 1) * k) := by
      rw [hk, pow_two, mul_assoc]
    have hbpos : 0 < (p - 1) * k := by
      rw [hform] at hn
      exact Nat.pos_of_mul_pos_left hn
    have hpb : ¬ p ∣ (p - 1) * k := by
      intro h
      apply hpn
      rw [hform]
      exact dvd_mul_of_dvd_right h _
    have heq : Nat.totient (p * ((p - 1) * k)) = Nat.totient n := by
      rw [hform, Nat.totient_mul_of_prime_of_not_dvd hp hpb,
        totient_mul_of_dvd ha (dvd_mul_right _ _)]
    have hm := unique (p * ((p - 1) * k)) heq
    rw [hform] at hm
    have : p = p - 1 := Nat.eq_of_mul_eq_mul_right hbpos hm
    omega

/-- Every positive counterexample is divisible by 2²·3²·7²·43². -/
theorem forced_divisor {n : ℕ} (hn : 0 < n)
    (hunique : ¬ CarmichaelTotientFor n) : 3261636 ∣ n := by
  have h4 : 4 ∣ n := by
    simpa using prime_square_forcing hn hunique Nat.prime_two (by simp)
  have h9 : 9 ∣ n := by
    simpa using prime_square_forcing hn hunique (show Nat.Prime 3 by norm_num) (by simpa using h4)
  have h36 : 36 ∣ n := by
    exact (show Nat.Coprime 4 9 by norm_num).mul_dvd_of_dvd_of_dvd h4 h9
  have h49 : 49 ∣ n := by
    simpa using prime_square_forcing hn hunique (show Nat.Prime 7 by norm_num) (by simpa using h36)
  have h1764 : 1764 ∣ n := by
    exact (show Nat.Coprime 36 49 by norm_num).mul_dvd_of_dvd_of_dvd h36 h49
  have h1849 : 1849 ∣ n := by
    simpa using prime_square_forcing hn hunique (show Nat.Prime 43 by norm_num) (by simpa using h1764)
  exact (show Nat.Coprime 1764 1849 by norm_num).mul_dvd_of_dvd_of_dvd h1764 h1849

end CarmichaelTotient.Counterexample

example : ∀ {n p : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → Nat.Prime p →
    (p - 1) ^ 2 ∣ n → p ^ 2 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.prime_square_forcing
example : ∀ {n : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → 3261636 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.forced_divisor
#print axioms CarmichaelTotient.Counterexample.prime_square_forcing
#print axioms CarmichaelTotient.Counterexample.forced_divisor
