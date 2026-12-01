/-
Copyright 2026 WZMStudio. Licensed under the Apache License, Version 2.0.
An independent formalization of a classical elementary Giuga-number classification.
-/
import Mathlib

set_option autoImplicit false

namespace AgohGiuga.ThreePrimeFactors

/-- The local Giuga divisibility criterion for three distinct prime factors. -/
def LocalCriterion (p q r : ℕ) : Prop :=
  p ∣ q * r - 1 ∧ q ∣ p * r - 1 ∧ r ∣ p * q - 1

/-- The only ordered triple of distinct primes satisfying the local Giuga criterion
is `(2, 3, 5)`. This is a classification of three-factor candidates, not a proof
of the Agoh–Giuga conjecture. -/
theorem classification (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    LocalCriterion p q r ↔ p = 2 ∧ q = 3 ∧ r = 5 := by
  constructor
  · rintro ⟨hdp, hdq, hdr⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have hpq1 : 1 ≤ p * q := by nlinarith
    have hpr1 : 1 ≤ p * r := by nlinarith
    have hqr1 : 1 ≤ q * r := by nlinarith
    let S := p * q + p * r + q * r - 1
    have hS : S + 1 = p * q + p * r + q * r := by dsimp [S]; omega
    have hpS : p ∣ S := by
      have heq : S = p * q + p * r + (q * r - 1) := by dsimp [S]; omega
      rw [heq]
      exact dvd_add (dvd_add (dvd_mul_right p q) (dvd_mul_right p r)) hdp
    have hqS : q ∣ S := by
      have heq : S = p * q + q * r + (p * r - 1) := by dsimp [S]; omega
      rw [heq]
      exact dvd_add (dvd_add (dvd_mul_left q p) (dvd_mul_right q r)) hdq
    have hrS : r ∣ S := by
      have heq : S = p * r + q * r + (p * q - 1) := by dsimp [S]; omega
      rw [heq]
      exact dvd_add (dvd_add (dvd_mul_left r p) (dvd_mul_left r q)) hdr
    have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
    have hcop_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
    have hcop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
    have hN : p * q * r ∣ S :=
      (hcop_pr.mul_left hcop_qr).mul_dvd_of_dvd_of_dvd
        (hcop_pq.mul_dvd_of_dvd_of_dvd hpS hqS) hrS
    have hSpos : 0 < S := by nlinarith
    have hbound := Nat.le_of_dvd hSpos hN
    have hp_eq : p = 2 := by
      by_contra hne
      have hp3 : 3 ≤ p := by omega
      have h1 : p * q ≤ q * r := by nlinarith [Nat.mul_le_mul_left q (show p ≤ r by omega)]
      have h2 : p * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      have h3 := Nat.mul_le_mul_right (q * r) hp3
      nlinarith
    subst p
    have hq_eq : q = 3 := by
      by_contra hne
      have hq4 : 4 ≤ q := by omega
      have h4 := Nat.mul_le_mul_right r hq4
      nlinarith
    subst q
    have hrle : r ≤ 5 := by nlinarith
    have hrne : r ≠ 4 := by
      rintro rfl
      norm_num at hr
    have hr_eq : r = 5 := by omega
    exact ⟨rfl, rfl, hr_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [LocalCriterion]

/-- In particular the corresponding three-factor number is exactly 30. -/
theorem product_eq_thirty (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (h : LocalCriterion p q r) :
    p * q * r = 30 := by
  obtain ⟨rfl, rfl, rfl⟩ := (classification p q r hp hq hr hpq hqr).mp h
  norm_num

end AgohGiuga.ThreePrimeFactors

example (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    (p ∣ q * r - 1 ∧ q ∣ p * r - 1 ∧ r ∣ p * q - 1) ↔
      p = 2 ∧ q = 3 ∧ r = 5 :=
  _root_.AgohGiuga.ThreePrimeFactors.classification p q r hp hq hr hpq hqr

#print axioms AgohGiuga.ThreePrimeFactors.classification
#print axioms AgohGiuga.ThreePrimeFactors.product_eq_thirty
