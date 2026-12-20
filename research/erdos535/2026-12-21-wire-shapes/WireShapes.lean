import Std
namespace WireShapes
theorem disphenoid (a b c : Rat) :
   let x := (b^2+c^2-a^2)/8
   let y := (a^2+c^2-b^2)/8
   let z := (a^2+b^2-c^2)/8
   (4*(y+z)=a^2) ∧ (4*(x+z)=b^2) ∧ (4*(x+y)=c^2) := by
  dsimp
  constructor
  · grind
  · constructor <;> grind
theorem coordinateNonnegative (a b c : Rat) :
    (0 ≤ (b^2+c^2-a^2)/8 ∧ 0 ≤ (a^2+c^2-b^2)/8 ∧ 0 ≤ (a^2+b^2-c^2)/8)
    ↔ (a^2≤b^2+c^2 ∧ b^2≤a^2+c^2 ∧ c^2≤a^2+b^2) := by
  grind
theorem crossCorrection (a b h : Rat) :
    (a+b+h)^2-(a+h)^2-(b+h)^2=2*a*b-h^2 := by grind
theorem threshold (a b h : Rat) :
   (a+b+h)^2≤(a+h)^2+(b+h)^2 ↔ 2*a*b≤h^2 := by
  have he := crossCorrection a b h
  grind
theorem zeroCollapse (b c : Rat) (hb : 0≤b) (hc : 0≤c)
    (h₁ : b^2≤c^2) (h₂ : c^2≤b^2) : b=c := by
  have h : (b-c)*(b+c)=0 := by
    have he : b^2=c^2 := Rat.le_antisymm h₁ h₂
    have hr : (b-c)*(b+c) = b^2-c^2 := by grind
    rw [hr,he]
    grind
  rcases Rat.mul_eq_zero.mp h with hm | hp <;> grind
theorem square_pair_gap (s u : Rat) (_hs : 0<s) (hu : s<u) :
    max (s+s) (s+s)<u+u := by grind
#print axioms disphenoid
#print axioms coordinateNonnegative
#print axioms crossCorrection
#print axioms threshold
#print axioms zeroCollapse
#print axioms square_pair_gap
end WireShapes
