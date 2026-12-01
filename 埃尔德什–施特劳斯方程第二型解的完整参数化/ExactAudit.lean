import Proof

/-! Expanded root guards and a type-only check of the still-open parent problem. -/

set_option autoImplicit false

namespace TypeIIExactAudit

/-- Checks only the parent's type; it is deliberately not a proof of the parent. -/
theorem parent_type : (type_of% @_root_.Erdos242.erdos_242) =
    (∀ (n : ℕ), 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) := rfl

/-- Fully expanded independent target, with the solution resolved from `_root_`. -/
theorem expanded_target {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z) ↔
    ∃ a b c d : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧
      x = a * b * c ∧ y = p * a * c * d ∧ z = p * b * c * d ∧
      4 * a * b * c * d = p * d + a + b :=
  @_root_.Erdos242.TypeII.parametrization_iff p x y z hp hx hy hz hpx

theorem expanded_ordered_target {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z ∧ x < y ∧ y < z) ↔
    ∃ a b c d : ℕ,
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧
        x = a * b * c ∧ y = p * a * c * d ∧ z = p * b * c * d ∧
        4 * a * b * c * d = p * d + a + b) ∧ a < b ∧ b < p * d :=
  @_root_.Erdos242.TypeII.ordered_parametrization_iff p x y z hp hx hy hz hpx

/-- A nonempty strict example; the theorem still does not assert solvability for all primes. -/
theorem example_five :
    (4 / 5 : ℚ) = 1 / 2 + 1 / 5 + 1 / 10 ∧
    _root_.Erdos242.TypeII.Parameters 5 2 5 10 1 2 1 1 := by
  norm_num [_root_.Erdos242.TypeII.Parameters, Nat.Coprime]

end TypeIIExactAudit

#print axioms Erdos242.TypeII.parametrization_iff
#print axioms Erdos242.TypeII.parameter_recovery
#print axioms Erdos242.TypeII.parameters_unique
#print axioms Erdos242.TypeII.parameter_order
#print axioms Erdos242.TypeII.ordered_parametrization_iff
#print axioms TypeIIExactAudit.parent_type
#print axioms TypeIIExactAudit.expanded_target
#print axioms TypeIIExactAudit.expanded_ordered_target
#print axioms TypeIIExactAudit.example_five
