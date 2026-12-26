/- Exact original high-shell adapter, not an official submission. H3 is a literal
input whose independently verified proof is already upstream (PR #373943).
The actual local H1 and H2 proof values enter unchanged. -/
import V829LiteralFirst
import V826LiteralMiddle

namespace A023393OriginalHighJoined

def H3 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3793/1000:ℝ) ≤ r 6 ∧ r 6 < (3796/1000:ℝ)) → False

def H4 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3796/1000:ℝ)) → False

theorem full_high_from_exact_highest (highest : H3) : H4 := by
  intro r θ hm hu ho ht hd hr
  by_cases first : r 6 < (3785/1000:ℝ)
  · exact A023393OriginalFirstCompactLiteral.exact_first_compact_literal
      r θ hm hu ho ht hd ⟨hr.1, first⟩
  · by_cases middle : r 6 < (3793/1000:ℝ)
    · exact A023393OriginalMiddleLiteral.exact_middle_literal
        r θ hm hu ho ht hd ⟨le_of_not_gt first, middle⟩
    · exact highest r θ hm hu ho ht hd ⟨le_of_not_gt middle, hr.2⟩

end A023393OriginalHighJoined

#print axioms A023393OriginalHighJoined.full_high_from_exact_highest
