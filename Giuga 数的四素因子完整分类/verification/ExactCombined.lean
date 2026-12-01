/-
Copyright (c) 2026 WZMStudio (science-prince). Released under Apache 2.0.
Independent formalization of the classical four-prime Giuga classification.
This file does not prove the Agoh-Giuga conjecture.
-/
import FormalConjectures.Wikipedia.AgohGiuga

/-! Exact classification of four ordered prime factors satisfying Giuga divisibilities. -/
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
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  rcases h with ⟨h1,h2,h3,h4⟩
  let t := q*r*s+p*r*s+p*q*s+p*q*r-1
  have hqrs : 1 ≤ q*r*s := Nat.succ_le_of_lt (by positivity)
  have hprs : 1 ≤ p*r*s := Nat.succ_le_of_lt (by positivity)
  have hpqs : 1 ≤ p*q*s := Nat.succ_le_of_lt (by positivity)
  have hpqr : 1 ≤ p*q*r := Nat.succ_le_of_lt (by positivity)
  have d1 : p ∣ t := by
    change p ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hqrs h1 (r*s+q*s+q*r) using 1
    congr 1
    ring
  have d2 : q ∣ t := by
    change q ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hprs h2 (r*s+p*s+p*r) using 1
    congr 1
    ring
  have d3 : r ∣ t := by
    change r ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hpqs h3 (q*s+p*s+p*q) using 1
    congr 1
    ring
  have d4 : s ∣ t := by
    change s ∣ q*r*s+p*r*s+p*q*s+p*q*r-1
    convert lift_dvd hpqr h4 (q*r+p*r+p*q) using 1
    congr 1
    ring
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
  have : k = 1 := by
    have : k < 2 := by exact_mod_cast kl
    omega
  simpa [this] using he


/-- The smallest two factors must be 2 and 3. -/
theorem first_two {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : LocalConditions p q r s) : p = 2 ∧ q = 3 := by
  have he := reciprocal_eq_one hp hq hr hs hpq hqr hrs h
  have p2 := hp.two_le
  have hq3 : q = 3 := by
    by_contra hn
    have q4 : q ≠ 4 := by rintro rfl; norm_num at hq
    have r6 : r ≠ 6 := by rintro rfl; norm_num at hr
    have s8 : s ≠ 8 := by rintro rfl; norm_num at hs
    have s9 : s ≠ 9 := by rintro rfl; norm_num at hs
    have s10 : s ≠ 10 := by rintro rfl; norm_num at hs
    have q5 : (5:ℚ) ≤ q := by exact_mod_cast (show 5 ≤ q by omega)
    have r7 : (7:ℚ) ≤ r := by exact_mod_cast (show 7 ≤ r by omega)
    have s11 : (11:ℚ) ≤ s := by exact_mod_cast (show 11 ≤ s by omega)
    have p2Q : (2:ℚ) ≤ p := by exact_mod_cast p2
    have b1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) p2Q
    have b2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) q5
    have b3 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<7) r7
    have b4 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<11) s11
    have b0 : (0:ℚ) < 1/((p:ℚ)*q*r*s) := by positivity
    linarith
  exact ⟨by omega, hq3⟩

/-- Complete, unbounded classification; both displayed alternatives really satisfy the conditions. -/
theorem classification {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    LocalConditions p q r s ↔
      (p = 2 ∧ q = 3 ∧ r = 7 ∧ s = 41) ∨
      (p = 2 ∧ q = 3 ∧ r = 11 ∧ s = 13) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := first_two hp hq hr hs hpq hqr hrs h
    have he := reciprocal_eq_one hp hq hr hs hpq hqr hrs h
    have r0 : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    have s0 : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne_zero
    field_simp at he
    norm_num at he
    have hpolyQ : (r:ℚ)*s+1 = 6*r+6*s := by nlinarith [he]
    have hpoly : r*s+1 = 6*r+6*s := by exact_mod_cast hpolyQ
    have r7 : 7 ≤ r := by
      by_contra hh
      have : r ≤ 6 := by omega
      interval_cases r <;> first | (norm_num at hr; done) | (norm_num at hpoly ⊢ <;> omega)
    have r12 : r ≤ 12 := by
      by_contra hh
      have r13 : 13 ≤ r := by omega
      have hmul : (r-6)*(s-6) = 35 := by
        have hr6 : 6 ≤ r := by omega
        have hs6 : 6 ≤ s := by omega
        have er : r-6+6=r := Nat.sub_add_cancel hr6
        have es : s-6+6=s := Nat.sub_add_cancel hs6
        nlinarith [hpoly]
      have low : 42 ≤ (r-6)*(s-6) := by
        have h1 : 7 ≤ r-6 := by omega
        have h2 : 6 ≤ s-6 := by omega
        nlinarith
      omega
    interval_cases r <;> first | (norm_num at hr; done) | (norm_num at hpoly ⊢ <;> omega)
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num [LocalConditions]

/-- The products of the classified quadruples are 858 and 1722. -/
theorem product_classification {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : LocalConditions p q r s) : p*q*r*s = 858 ∨ p*q*r*s = 1722 := by
  rcases (classification hp hq hr hs hpq hqr hrs).mp h with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num

/-- No classified quadruple can also satisfy all Korselt divisibilities. -/
theorem excludes_korselt {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : LocalConditions p q r s) :
    ¬ (p-1 ∣ p*q*r*s-1 ∧ q-1 ∣ p*q*r*s-1 ∧
       r-1 ∣ p*q*r*s-1 ∧ s-1 ∣ p*q*r*s-1) := by
  rcases (classification hp hq hr hs hpq hqr hrs).mp h with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num

end AgohGiuga.FourPrimeFactors
#print axioms AgohGiuga.FourPrimeFactors.reciprocal_integer
#print axioms AgohGiuga.FourPrimeFactors.reciprocal_eq_one
#print axioms AgohGiuga.FourPrimeFactors.first_two
#print axioms AgohGiuga.FourPrimeFactors.classification
#print axioms AgohGiuga.FourPrimeFactors.product_classification
#print axioms AgohGiuga.FourPrimeFactors.excludes_korselt


/-! Exact guards: the original parent is checked only as a type, never used as a proof. -/
example : (type_of% @_root_.AgohGiuga.agoh_giuga) =
    _root_.AgohGiuga.AgohGiugaCongr := rfl

example (p q r s : ℕ) : _root_.AgohGiuga.FourPrimeFactors.LocalConditions p q r s ↔
    p ∣ q*r*s-1 ∧ q ∣ p*r*s-1 ∧ r ∣ p*q*s-1 ∧ s ∣ p*q*r-1 := Iff.rfl

example {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    (p ∣ q*r*s-1 ∧ q ∣ p*r*s-1 ∧ r ∣ p*q*s-1 ∧ s ∣ p*q*r-1) ↔
      (p = 2 ∧ q = 3 ∧ r = 7 ∧ s = 41) ∨
      (p = 2 ∧ q = 3 ∧ r = 11 ∧ s = 13) :=
  _root_.AgohGiuga.FourPrimeFactors.classification hp hq hr hs hpq hqr hrs

example {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : p ∣ q*r*s-1 ∧ q ∣ p*r*s-1 ∧ r ∣ p*q*s-1 ∧ s ∣ p*q*r-1) :
    p*q*r*s = 858 ∨ p*q*r*s = 1722 :=
  _root_.AgohGiuga.FourPrimeFactors.product_classification hp hq hr hs hpq hqr hrs h

example {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : p ∣ q*r*s-1 ∧ q ∣ p*r*s-1 ∧ r ∣ p*q*s-1 ∧ s ∣ p*q*r-1) :
    ¬ (p-1 ∣ p*q*r*s-1 ∧ q-1 ∣ p*q*r*s-1 ∧
       r-1 ∣ p*q*r*s-1 ∧ s-1 ∣ p*q*r*s-1) :=
  _root_.AgohGiuga.FourPrimeFactors.excludes_korselt hp hq hr hs hpq hqr hrs h

#print axioms AgohGiuga.FourPrimeFactors.reciprocal_integer
#print axioms AgohGiuga.FourPrimeFactors.reciprocal_eq_one
#print axioms AgohGiuga.FourPrimeFactors.first_two
#print axioms AgohGiuga.FourPrimeFactors.classification
#print axioms AgohGiuga.FourPrimeFactors.product_classification
#print axioms AgohGiuga.FourPrimeFactors.excludes_korselt
