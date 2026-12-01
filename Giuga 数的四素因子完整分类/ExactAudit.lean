import Proof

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
