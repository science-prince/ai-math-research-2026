import Init.Omega

namespace DeficitThreeLocal

/-- The two replacement mates meet at least one omission each. Only three distinct
    slots can be omissions, so some replacement keeps the secondary optimum. -/
theorem exact_swap_budget (a b c d : Nat)
    (h₁ : 1 ≤ a+b) (h₂ : 1 ≤ c+d) (hmax : a+b+c+d ≤ 3) :
    a+b = 1 ∨ c+d = 1 := by omega

/-- Of the two untouched incidences with distinct B coordinates, at least one
    avoids the replacement B-hole. -/
theorem surviving_single_hit {V : Type} (b₁ b₂ newB : V) (h : b₁ ≠ b₂) :
    b₁ ≠ newB ∨ b₂ ≠ newB := by
  classical
  by_cases h₁ : b₁ = newB
  · right
    intro h₂
    exact h (h₁.trans h₂.symm)
  · exact Or.inl h₁

/-- Arithmetic remainder after the size/parity accounting for a critical core. -/
theorem critical_order (n Z h₃ h₄ singleton excess : Nat)
    (hz : Z ≤ 3) (hf : h₄ ≤ Z) (hh : h₃+h₄+Z ≤ 9)
    (hcover : n ≤ 3*h₃+4*h₄)
    (hedge : 3*n + 2*singleton + 4*excess ≤ 5+6*h₃+16*h₄)
    (hparity : Z=2 → n%2=0 → h₄=2 → h₃=5 → 3≤singleton) :
    n≤21 := by
  by_cases hz3 : Z=3
  · omega
  by_cases hz2 : Z=2
  · have h₁ : n ≤ 22 := by omega
    by_cases hn : n=22
    · have hh₄ : h₄=2 := by omega
      have hh₃ : h₃=5 := by omega
      have hs := hparity hz2 (by omega) hh₄ hh₃
      omega
    · omega
  · omega

#print axioms exact_swap_budget
#print axioms surviving_single_hit
#print axioms critical_order

end DeficitThreeLocal
