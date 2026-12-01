import FormalConjectures.Wikipedia.LehmerTotient
import Mathlib.Data.Nat.Totient

/-!
An independent elementary formalization of the classical three-prime obstruction
to Lehmer's totient problem. This does not resolve the original conjecture.
Copyright 2026 WZMStudio. Licensed under Apache-2.0.
-/

namespace LehmerTotient.ThreePrimeFactors

private lemma incompatible {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hpt : p ∣ n.totient) (h : n.totient ∣ n - 1) : False := by
  have h1 : p ∣ 1 := by
    have := Nat.dvd_sub hpn (hpt.trans h)
    simpa [show n - (n - 1) = 1 by omega] using this
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma no_square {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : n.totient ∣ n - 1) : ¬ p * p ∣ n := by
  intro hd
  apply incompatible hn hp ((dvd_mul_right p p).trans hd) _ h
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
  rw [← pow_two, Nat.totient_prime_pow hp (by omega : 0 < 2)]
  simp

private lemma sorted_obstruction {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (p * q * r).totient ∣ p * q * r - 1) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hn : 0 < p * q * r := by positivity
  have hn8 : 8 ≤ p * q * r :=
    Nat.mul_le_mul (Nat.mul_le_mul hp2 hq2) hr2
  have hn2 : 2 < p * q * r := by omega
  have hpne : p ≠ 2 := by
    intro he
    exact incompatible hn Nat.prime_two (he ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) r)
      ((even_iff_two_dvd.mp (Nat.totient_even hn2))) h
  have hp3 : 3 ≤ p := by omega
  have hpqne : p ≠ q := by
    intro he
    exact no_square hn hp h (he ▸ dvd_mul_right (p * p) r)
  have hqrne : q ≠ r := by
    intro he
    apply no_square hn hq h
    subst r
    exact ⟨p, by ring⟩
  have hprne : p ≠ r := by omega
  have hpqlt : p < q := by omega
  have hqrlt : q < r := by omega
  have hc1 := (Nat.coprime_primes hp hq).mpr hpqne
  have hc2 := (Nat.coprime_primes hp hr).mpr hprne
  have hc3 := (Nat.coprime_primes hq hr).mpr hqrne
  have hphi : (p * q * r).totient = (p - 1) * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul (hc2.mul_left hc3), Nat.totient_mul hc1,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  have hcomp : ¬ (p * q * r).Prime :=
    Nat.not_prime_mul (by nlinarith) hr.ne_one
  have hneq : (p * q * r).totient ≠ p * q * r - 1 :=
    fun he => hcomp ((Nat.totient_eq_iff_prime hn).mp he)
  obtain ⟨k, hk⟩ := h
  have hk2 : 2 ≤ k := by
    by_contra hk2
    interval_cases k <;> simp_all <;> omega
  have hbound : 2 * ((p - 1) * (q - 1) * (r - 1)) + 1 ≤ p * q * r := by
    have : 2 * ((p - 1) * (q - 1) * (r - 1)) ≤ p * q * r - 1 := by
      rw [hk, hphi]
      nlinarith
    omega
  have hp_eq : p = 3 := by
    by_contra hp_eq
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := by intro he; subst p; norm_num at hp
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hp5
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 5 ≤ q by omega)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 5 ≤ r by omega)
    rw [ha, hb, hc] at hbound
    rw [show 5+a-1 = 4+a by omega, show 5+b-1 = 4+b by omega,
      show 5+c-1 = 4+c by omega] at hbound
    nlinarith [Nat.zero_le (a*b*c), Nat.zero_le (a*b),
      Nat.zero_le (a*c), Nat.zero_le (b*c)]
  subst p
  have hq5 : 5 ≤ q := by
    have : q ≠ 4 := by intro he; subst q; norm_num at hq
    omega
  have hq_eq : q = 5 := by
    by_contra hq_eq
    have hq7 : 7 ≤ q := by
      have : q ≠ 6 := by intro he; subst q; norm_num at hq
      omega
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hq7
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 8 ≤ r by omega)
    rw [hb, hc] at hbound
    rw [show 7+b-1 = 6+b by omega, show 8+c-1 = 7+c by omega] at hbound
    nlinarith [Nat.zero_le (b*c)]
  subst q
  have hr15 : r ≤ 15 := by
    have : r - 1 + 1 = r := by omega
    norm_num at hbound
    omega
  have hdiv : (3 - 1) * (5 - 1) * (r - 1) ∣ 3 * 5 * r - 1 := by
    rw [← hphi]
    exact ⟨k, hk⟩
  interval_cases r <;> norm_num at hr <;> norm_num at hdiv

/-- A product of three primes, with repetition allowed, cannot be a Lehmer witness. -/
theorem not_totient_dvd (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) : ¬ (p * q * r).totient ∣ p * q * r - 1 := by
  intro h
  rcases le_total p q with hpq | hqp
  · rcases le_total q r with hqr | hrq
    · exact sorted_obstruction hp hq hr hpq hqr h
    · rcases le_total p r with hpr | hrp
      · apply sorted_obstruction hp hr hq hpr hrq
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      · apply sorted_obstruction hr hp hq hrp hpq
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
  · rcases le_total p r with hpr | hrp
    · apply sorted_obstruction hq hp hr hqp hpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    · rcases le_total q r with hqr | hrq
      · apply sorted_obstruction hq hr hp hqr hrp
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      · apply sorted_obstruction hr hq hp hrq hqp
        simpa [mul_comm, mul_left_comm, mul_assoc] using h

end LehmerTotient.ThreePrimeFactors

example : ∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
    ¬ Nat.totient (p * q * r) ∣ p * q * r - 1 :=
  @_root_.LehmerTotient.ThreePrimeFactors.not_totient_dvd
#print axioms LehmerTotient.ThreePrimeFactors.not_totient_dvd
