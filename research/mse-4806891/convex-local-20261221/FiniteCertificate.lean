import Std

namespace MidsquareLocal

def sqResidue (p n : Nat) : Prop := ∃ a : Fin p, a.val ^ 2 % p = n % p
instance (p n : Nat) : Decidable (sqResidue p n) := by
  unfold sqResidue
  infer_instance

def nonsqOrZero (p n : Nat) : Prop := n % p = 0 ∨ ¬ sqResidue p n
instance (p n : Nat) : Decidable (nonsqOrZero p n) := by
  unfold nonsqOrZero
  infer_instance

def monochromatic (p i t : Nat) : Prop :=
  (sqResidue p t ∧ sqResidue p (t + 1) ∧
    sqResidue p (t + i) ∧ sqResidue p (t + 1 + i)) ∨
  (nonsqOrZero p t ∧ nonsqOrZero p (t + 1) ∧
    nonsqOrZero p (t + i) ∧ nonsqOrZero p (t + 1 + i))
instance (p i t : Nat) : Decidable (monochromatic p i t) := by
  unfold monochromatic
  infer_instance

theorem noPattern5 : ∀ i t : Fin 5, i.val ^ 2 % 5 = 4 → ¬ monochromatic 5 i.val t.val := by
  decide +kernel

theorem noPattern13 : ∀ i t : Fin 13, i.val ^ 2 % 13 = 12 → ¬ monochromatic 13 i.val t.val := by
  decide +kernel

theorem pattern17 : ∀ i t : Fin 17, i.val ^ 2 % 17 = 16 →
    (monochromatic 17 i.val t.val ↔ (i.val = 4 ∧ t.val = 6) ∨ (i.val = 13 ∧ t.val = 10)) := by
  decide +kernel

theorem noSquareClass17 : ∀ i t : Fin 17, i.val ^ 2 % 17 = 16 →
    ¬ (sqResidue 17 t.val ∧ sqResidue 17 (t.val + 1) ∧
      sqResidue 17 (t.val + i.val) ∧ sqResidue 17 (t.val + 1 + i.val)) := by
  decide +kernel

theorem scopeWitness148 :
    let a2 : Int := 10201
    let b2 : Int := 38025
    let c2 : Int := 30625
    let d2 : Int := 2801
    let e2 : Int := 21904
    a2 + c2 = b2 + d2 ∧ a2 + c2 ≤ 2 * e2 ∧
    2 * e2^2 + a2^2 + 2*b2^2 + c2^2 = 2*(a2+c2)*e2+2*a2*b2+2*b2*c2 ∧
    e2 + a2 - b2 < 0 ∧ (52:Int)^2 < d2 ∧ d2 < (53:Int)^2 := by
  decide +kernel

theorem sourceScopeWitness49202 :
    let a : Int := 41
    let b : Int := 181
    let c : Int := 289
    let d : Int := 229
    let e2 : Int := 49202
    a^2 + c^2 = b^2 + d^2 ∧ a^2 + c^2 ≤ 2 * e2 ∧
    2 * e2^2 + a^4 + 2*b^4 + c^4 = 2*(a^2+c^2)*e2+2*a^2*b^2+2*b^2*c^2 ∧
    e2 + b^2 - c^2 < 0 ∧ (221:Int)^2 < e2 ∧ e2 < (222:Int)^2 := by
  decide +kernel

#print axioms noPattern5
#print axioms noPattern13
#print axioms pattern17
#print axioms noSquareClass17
#print axioms scopeWitness148
#print axioms sourceScopeWitness49202

end MidsquareLocal
