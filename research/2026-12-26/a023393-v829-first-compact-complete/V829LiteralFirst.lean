/- The literal statement below is copied from the merged parent file (Git blob b570d491af632eccd17d99a780b1580e1be992e5). Only the surrounding research namespace is local. -/
import V829FirstCompactRaw

namespace A023393OriginalFirstCompactLiteral
def H1 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) → False

theorem exact_first_compact_literal : H1 := by
  intro r θ hm hu ho ht hd hr
  exact A023393OriginalFirstCompact.physical_first_compact_band ⟨hm,hu,ht,hd⟩ ho ⟨hr.1,hr.2.le⟩

end A023393OriginalFirstCompactLiteral
#print axioms A023393OriginalFirstCompactLiteral.exact_first_compact_literal
