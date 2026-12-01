example : ∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
    ¬ Nat.totient (p * q * r) ∣ p * q * r - 1 :=
  @_root_.LehmerTotient.ThreePrimeFactors.not_totient_dvd

#print axioms LehmerTotient.ThreePrimeFactors.not_totient_dvd
