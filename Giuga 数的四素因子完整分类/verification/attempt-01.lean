/-
Copyright (c) 2026 WZMStudio (science-prince). Released under Apache 2.0.
Independent formalization of the classical four-prime Giuga classification.
This file does not prove the Agoh-Giuga conjecture.
-/
import FormalConjectures.Wikipedia.AgohGiuga

namespace AgohGiuga.FourPrimeFactors

/-- Giuga's local divisibility conditions for four ordered prime factors. -/
def LocalConditions (p q r s : ℕ) : Prop :=
  p ∣ q*r*s-1 ∧ q ∣ p*r*s-1 ∧ r ∣ p*q*s-1 ∧ s ∣ p*q*r-1

private theorem lift_dvd {p a : ℕ} (ha : 1 ≤ a) (h : p ∣ a-1) (b : ℕ) :
    p ∣ a+p*b-1 := by
  have he : a+p*b-1 = (a-1)+p*b := by omega
  rw [he]
  exact dvd_add h (dvd_mul_right p b)

/-- Coprime local conditions give a positive integral reciprocal sum. -/
theorem reciprocal_integer {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : LocalConditions p q r s) :
    ∃ k : ℕ, 0 < k ∧
      (1/(p:ℚ)+1/(q:ℚ)+1/(r:ℚ)+1/(s:ℚ)-1/((p:ℚ)*q*r*s)) = k := by
  rcases h with ⟨h1,h2,h3,h4⟩
  let t := q*r*s+p*r*s+p*q*s+p*q*r-1
  have hqrs : 1 ≤ q*r*s := Nat.succ_le_of_lt (by positivity)
  have hprs : 1 ≤ p*r*s := Nat.succ_le_of_lt (by positivity)
  have hpqs : 1 ≤ p*q*s := Nat.succ_le_of_lt (by positivity)
  have hpqr : 1 ≤ p*q*r := Nat.succ_le_of_lt (by positivity)
  have d1 : p ∣ t := by
    change p ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hqrs h1 (r*s+q*s+q*r) using 1 <;> congr 1 <;> ring
  have d2 : q ∣ t := by
    change q ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hprs h2 (r*s+p*s+p*r) using 1 <;> congr 1 <;> ring
  have d3 : r ∣ t := by
    change r ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hpqs h3 (q*s+p*s+p*q) using 1 <;> congr 1 <;> ring
  have d4 : s ∣ t := by
    change s ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hpqr h4 (q*r+p*r+p*q) using 1 <;> congr 1 <;> ring
  have c12 := (Nat.coprime_primes hp hq).2 (ne_of_lt hpq)
  have c13 := (Nat.coprime_primes hp hr).2 (ne_of_lt (lt_trans hpq hqr))
  have c14 := (Nat.coprime_primes hp hs).2 (ne_of_lt (lt_trans hpq (lt_trans hqr hrs)))
  have c23 := (Nat.coprime_primes hq hr).2 (ne_of_lt hqr)
  have c24 := (Nat.coprime_primes hq hs).2 (ne_of_lt (lt_trans hqr hrs))
  have c34 := (Nat.coprime_primes hr hs).2 (ne_of_lt hrs)
  have dvdN : p*q*r*s ∣ t :=
    ((c14.mul_left c24).mul_left c34).mul_dvd_of_dvd_of_dvd
      ((c13.mul_left c23).mul_dvd_of_dvd_of_dvd
        (c12.mul_dvd_of_dvd_of_dvd d1 d2) d3) d4
  obtain ⟨k,hk⟩ := dvdN
  have ht : 0 < t := by dsimp [t]; omega
  have hkpos : 0 < k := by
    by_contra hh
    have : k = 0 := by omega
    subst k
    simp at hk
    omega
  refine ⟨k,hkpos,?_⟩
  have he : q*r*s+p*r*s+p*q*s+p*q*r = p*q*r*s*k+1 := by
    dsimp [t] at hk
    omega
  have heQ : (q:ℚ)*r*s+p*r*s+p*q*s+p*q*r = p*q*r*s*k+1 := by exact_mod_cast he
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have q0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have r0 : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have s0 : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne_zero
  field_simp
  nlinarith [heQ]

/-- For four distinct primes the positive integer is exactly one. -/
theorem reciprocal_eq_one {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : LocalConditions p q r s) :
    1/(p:ℚ)+1/(q:ℚ)+1/(r:ℚ)+1/(s:ℚ)-1/((p:ℚ)*q*r*s) = 1 := by
  obtain ⟨k,hk,he⟩ := reciprocal_integer hp hq hr hs hpq hqr hrs h
  have p2 : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have q3 : (3:ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := hp.two_le; omega)
  have r4 : (4:ℚ) ≤ r := by exact_mod_cast (show 4 ≤ r by have := hp.two_le; omega)
  have s5 : (5:ℚ) ≤ s := by exact_mod_cast (show 5 ≤ s by have := hp.two_le; omega)
  have b1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) p2
  have b2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3) q3
  have b3 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4) r4
  have b4 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) s5
  have b0 : (0:ℚ) < 1/((p:ℚ)*q*r*s) := by positivity
  have kl : (k:ℚ) < 2 := by linarith
  have : k = 1 := by have : k < 2 := by exact_mod_cast kl; omega
  simpa [this] using he

end AgohGiuga.FourPrimeFactors
#print axioms AgohGiuga.FourPrimeFactors.reciprocal_integer
#print axioms AgohGiuga.FourPrimeFactors.reciprocal_eq_one
