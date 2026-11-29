import NisanSensitivity

example : ∀ (n : ℕ), 4 ∣ n → 0 < n →
    StrongSensitivityConjecture.sensitivity (StrongSensitivityConjecture.nisanExample n) = n / 2 + 2 :=
  _root_.OMA.solution

#print axioms OMA.solution
