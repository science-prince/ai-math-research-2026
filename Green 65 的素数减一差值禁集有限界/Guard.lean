example : (type_of% @_root_.Green65.green_65.variants.prime_minus_one) =
    _root_.Green65.LargeDifferencePattern _root_.Green65.IsPrimeMinusOne := rfl

example : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N →
    (∀ x ∈ A, ∀ y ∈ A, x < y →
      ¬ _root_.Green65.IsPrimeMinusOne ((y : ℤ) - x)) →
    7 * A.card ≤ 2 * N + 12 :=
  @_root_.Green65.PrimeMinusOneFinite.seven_block_bound

example : ∀ (N : ℕ) (A : Finset ℤ), A ⊆ Finset.Icc 1 (N : ℤ) →
    (∀ x ∈ A, ∀ y ∈ A, x < y →
      ¬ _root_.Green65.IsPrimeMinusOne (y - x)) →
    7 * A.card ≤ 2 * N + 12 :=
  @_root_.Green65.PrimeMinusOneFinite.integer_interval_bound

#print axioms Green65.PrimeMinusOneFinite.not_gap
#print axioms Green65.PrimeMinusOneFinite.separated
#print axioms Green65.PrimeMinusOneFinite.local_seven
#print axioms Green65.PrimeMinusOneFinite.interval_card_bound
#print axioms Green65.PrimeMinusOneFinite.seven_block_bound
#print axioms Green65.PrimeMinusOneFinite.local_seven_sharp
#print axioms Green65.PrimeMinusOneFinite.integer_interval_bound
