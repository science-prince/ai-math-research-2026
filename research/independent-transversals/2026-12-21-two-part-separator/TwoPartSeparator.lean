import Std
namespace TwoPartSeparator

def phi (s : Rat) : Rat := (2-s/2)*(1-s/2)

theorem pairIdentity (r t : Rat) :
    t*(r-1) - phi (4-(r+t)) = (r-t)*(2+t-r)/4 := by
  unfold phi
  grind

theorem pairLower (r t : Rat) (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 2) :
    phi (4-(r+t)) ≤ t*(r-1) := by
  have a : 0 ≤ r-t := by grind
  have b : 0 ≤ 2+t-r := by grind
  have E := pairIdentity r t
  have H := Rat.mul_nonneg a b
  grind

theorem phiAntitone (s t : Rat) (_hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) :
    phi t ≤ phi s := by
  have E : phi s-phi t=(t-s)*(6-s-t)/4 := by unfold phi; grind
  have H := Rat.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ 6-s-t by grind)
  grind

theorem costIdentity (A B x y C L : Rat) :
    phi (A+B-x-y)-L*(1-C*(A-x)*(B-y)) =
    phi (A+B)-L*(1-C*A*B)+(3-A-B)*(x+y)/2+(x+y)^2/4-
      L*C*(B*x+A*y)+L*C*x*y := by
  unfold phi
  grind

theorem scalarGate (A B X x y C L : Rat)
    (hA : A ≤ X) (hB : B ≤ X) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hE : L*(1-C*A*B) ≤ phi (A+B))
    (hT : L*C*X ≤ (3-A-B)/2) :
    L*(1-C*(A-x)*(B-y)) ≤ phi (A+B-x-y) := by
  have e := costIdentity A B x y C L
  have p1 : B*x + A*y ≤ X*(x+y) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hB hx
    have h2 := Rat.mul_le_mul_of_nonneg_right hA hy
    grind
  have lc := Rat.mul_nonneg hL hC
  have xy := Rat.mul_nonneg hx hy
  have p2 := Rat.mul_le_mul_of_nonneg_left p1 lc
  have p3 := Rat.mul_le_mul_of_nonneg_right hT (show 0 ≤ x+y by grind)
  have p4 := Rat.mul_nonneg lc xy
  have p5 := Rat.mul_nonneg (show 0 ≤ x+y by grind) (show 0 ≤ x+y by grind)
  grind

theorem capEndpoint (S Y : Rat) (hS : S ≤ 2) (hY : Y ≤ S/2) :
    1-S/4 ≤ (3-S)*(1-Y/2)-phi S := by
  have E : (3-S)*(1-Y/2)-phi S = 1-S/4+(3-S)*(S/2-Y)/2 := by
    unfold phi
    grind
  have H := Rat.mul_nonneg (show 0 ≤ 3-S by grind) (show 0 ≤ S/2-Y by grind)
  grind

theorem symmetricEndpoint (h : Rat) :
    phi (2*h) = 2*(1-h)*(1-h/2) := by unfold phi; grind

theorem asymmetricExample :
    phi ((2:Rat)/3+1/6) = (133/132)*(1-(1/6)/2) := by unfold phi; grind

theorem maskedExample :
    phi ((3:Rat)/5+3/5) = (56/55)*(1-(5/4)*(3/5)*(3/5)) ∧
    (56/55:Rat)*(5/4)*(3/5) ≤ (3-3/5-3/5)/2 ∧
    (5/4:Rat)*(3/4) ≤ 1 := by
  constructor
  · unfold phi; grind
  · constructor <;> grind

theorem samePairExample :
    (10*9)*(8*7)^2 = (282240:Nat) := by decide

#print axioms pairLower
#print axioms phiAntitone
#print axioms costIdentity
#print axioms scalarGate
#print axioms capEndpoint
#print axioms symmetricEndpoint
#print axioms asymmetricExample
#print axioms maskedExample
#print axioms samePairExample

end TwoPartSeparator
