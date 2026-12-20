import Std
namespace MidsquareParabola
def f (a b c t : Rat) : Rat := a*t^2+b*t+c
theorem complexExpansion (a b c u v : Rat) :
    a*(u^2-v^2)+b*u+c = f a b c u-a*v^2 ∧
    2*a*u*v+b*v = v*(2*a*u+b) := by
  constructor
  · unfold f
    grind
  · grind
theorem criticalSquare (a d w : Rat) (h : 4*a*d=1) :
    w^2+(a*w^2-d)^2=(a*w^2+d)^2 := by
  have e : w^2+(a*w^2-d)^2-(a*w^2+d)^2=(1-4*a*d)*w^2 := by grind
  rw [h] at e
  grind
theorem axisMid0 (a c : Rat) : f a 0 c (1/2)-a/4=c := by
  unfold f
  grind
theorem axisMid1 (a c : Rat) : f a (-2*a) c (1/2)-a/4=f a (-2*a) c 1 := by
  unfold f
  grind
theorem centerValueAndDerivative (a b c : Rat) :
    f a b c (1/2)-a/4=b/2+c ∧
    a+b=f a b c 1-f a b c 0 := by
  constructor <;> unfold f <;> grind
theorem bothCornersNoAxisCross (a c : Rat) (_ha : a ≠ 0)
    (h0 : c=0 ∨ c=1) (h1 : a+c=0 ∨ a+c=1)
    (hcross : c=1/2+a/4) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> grind
theorem bothCornersNoDiagonalCross (a b c : Rat) (_ha : a ≠ 0)
    (h0 : c=0 ∨ c=1) (h1 : a+b+c=0 ∨ a+b+c=1)
    (hd : a+b=1 ∨ a+b= -1) (hv : b/2+c=1/2) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases hd with hd | hd <;> grind
theorem criticalNoTwoCorners (a c d : Rat)
    (h0 : c=0 ∨ c=1) (h1 : a+c=0 ∨ a+c=1)
    (hcrit : c+d=0 ∨ c+d=1) (h : 4*a*d=1) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases hcrit with hcrit | hcrit <;> grind
theorem criticalNoDiagonalCross (a c d : Rat) (ha : a=1 ∨ a= -1)
    (hc : c=1/2) (hcrit : c+d=0 ∨ c+d=1) (h : 4*a*d=1) : False := by
  rcases ha with ha | ha <;> rcases hcrit with hcrit | hcrit <;> grind
theorem homogenizedLeading (a b c xi eta t s : Rat) :
    (s*t-xi*s^2)^2+(a*t^2+b*t*s+(c-eta)*s^2)^2 =
      a^2*t^4+s*(2*a*b*t^3+(1+b^2+2*a*(c-eta))*t^2*s+
        (2*b*(c-eta)-2*xi)*t*s^2+(xi^2+(c-eta)^2)*s^3) := by grind
theorem genus3 (g B : Int) (hB : B=10 ∨ B=12) (h : 2*g-2=4*(B-4)) :
    g=13 ∨ g=17 := by omega
theorem genus4 (g B : Int) (hB : B=12 ∨ B=14 ∨ B=16) (h : 2*g-2=8*(B-4)) :
    g=33 ∨ g=41 ∨ g=49 := by omega
#print axioms complexExpansion
#print axioms criticalSquare
#print axioms axisMid0
#print axioms axisMid1
#print axioms centerValueAndDerivative
#print axioms bothCornersNoAxisCross
#print axioms bothCornersNoDiagonalCross
#print axioms criticalNoTwoCorners
#print axioms criticalNoDiagonalCross
#print axioms homogenizedLeading
#print axioms genus3
#print axioms genus4
end MidsquareParabola
