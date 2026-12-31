import Init

namespace CubicPrimePowerNoGain
open Lean.Grind Std
variable {F : Type} [Field F]

def cubic (x : F) : F := x*x*x-x
def slope (x : F) : F := 3*x*x-1

theorem cubic_second_root_identity (x : F) :
    cubic ((-2:F)*x)-cubic x=(-3:F)*x*slope x := by
  unfold cubic slope
  grind only

theorem cubic_second_slope_identity (x : F) :
    slope ((-2:F)*x)=(4:F)*slope x+3 := by
  unfold slope
  grind only

theorem nonzero_simple_preimage (two : (2:F) ≠ 0) (three : (3:F) ≠ 0)
    {t x : F} (hit : cubic x=t) : ∃ y : F, y≠0 ∧ cubic y=t ∧ slope y≠0 := by
  by_cases tv : t=0
  · refine ⟨1,?_,?_,?_⟩
    · intro z
      have h : (2:F)=0 := by grind only
      exact two h
    · unfold cubic
      grind only
    · have h : slope (1:F)=2 := by unfold slope; grind only
      rw [h]
      exact two
  · by_cases crit : slope x=0
    · refine ⟨(-2:F)*x,?_,?_,?_⟩
      · intro z
        have h : x=0 := by grind only
        exact tv (by unfold cubic at hit; grind only)
      · have h := cubic_second_root_identity x
        grind only
      · rw [cubic_second_slope_identity,crit]
        grind only
    · exact ⟨x,by intro z; unfold cubic at hit; grind only,hit,crit⟩

#print axioms cubic_second_root_identity
#print axioms cubic_second_slope_identity
#print axioms nonzero_simple_preimage
end CubicPrimePowerNoGain
