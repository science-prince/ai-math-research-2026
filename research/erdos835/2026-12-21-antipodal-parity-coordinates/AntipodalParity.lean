import Std

namespace JohnsonAntipodalParity

theorem quarterWeightPolarization {a b c : Nat}
    (ha : a % 4 = 0) (hb : b % 4 = 0) (hc : c % 2 = 0)
    (hCard : 2 * c ≤ a + b) :
    ((a + b - 2 * c) / 4) % 2 =
      (a / 4 + b / 4 + c / 2) % 2 := by omega

theorem antipodalPairHalf {same opposite : Nat} :
    ((2 * same + 2 * opposite) / 2) % 2 = (same + opposite) % 2 := by omega

theorem simplexKernelOnlyConstant {I : Type} (coeff : I → Bool) (total : Bool)
    (h : ∀ j, Bool.xor total (coeff j) = false) :
    ∀ j, coeff j = total := by
  intro j
  have hj := h j
  cases total <;> cases he : coeff j <;> simp [he] at hj ⊢

theorem differentColorParity {b : Nat} (hb : b % 4 = 2) :
    ((16 - 1) * b / 2) % 2 = 1 ∧ (16 * b / 4) % 2 = 0 := by omega

theorem middleExteriorSplits {h j d : Nat} (hh : h = 2 * j + d) :
    (h + d) / 2 - j = d := by omega

example : 17 * 35357670 = (601080390 : Nat) := by decide
example : (2 : Nat)^15 = 32768 := by decide

#print axioms quarterWeightPolarization
#print axioms antipodalPairHalf
#print axioms simplexKernelOnlyConstant
#print axioms differentColorParity
#print axioms middleExteriorSplits

end JohnsonAntipodalParity
