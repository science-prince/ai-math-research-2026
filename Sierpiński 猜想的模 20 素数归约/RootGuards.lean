
example :
    (type_of% @_root_.SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp _
    exact h hp.two_le
  · intro h n hn
    exact _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty.mpr h n hn
example :
    (∀ n : ℕ, 2 ≤ n → _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty
example {n : ℕ} (hn : 2 ≤ n)
    (hbad : ¬ _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p % 20 = 1 :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors hn hbad
