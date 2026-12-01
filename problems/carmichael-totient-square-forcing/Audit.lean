import Proof

example : ∀ {n p : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → Nat.Prime p →
    (p - 1) ^ 2 ∣ n → p ^ 2 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.prime_square_forcing

example : ∀ {n : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → 3261636 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.forced_divisor

#print axioms CarmichaelTotient.Counterexample.prime_square_forcing
#print axioms CarmichaelTotient.Counterexample.forced_divisor
