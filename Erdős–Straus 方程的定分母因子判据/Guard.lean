
example (n x : ℕ) (hn : 2 < n) (hx : 1 ≤ x) (hxn : n < 4 * x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
    (∃ d : ℕ, 0 < d ∧ d < n * x ∧ d ∣ (n * x) ^ 2 ∧
      (4 * x - n) ∣ n * x + d ∧ (4 * x - n) ∣ n * x + (n * x) ^ 2 / d ∧
      (4 * x - n) * x < n * x + d) :=
  _root_.Erdos242.FixedDenominator.divisor_criterion n x hn hx hxn
#print axioms Erdos242.FixedDenominator.divisor_criterion
