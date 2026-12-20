import Std

namespace MidsquareBridge

/- Exact polynomial identities, without Mathlib or any project-specific declarations. -/

theorem cornerDiff (x y L : Int) :
    (x-L)^2 + y^2 - (x^2+y^2) = L * (L - 2*x) ∧
    x^2 + (y-L)^2 - (x^2+y^2) = L * (L - 2*y) ∧
    (x-L)^2 + (y-L)^2 - (x^2+y^2) = L * (2*L - 2*x - 2*y) := by
  constructor
  · grind
  constructor <;> grind

theorem rootOffset (a b c E : Int)
    (h : (a-b)^2 + (b-c)^2 = 2*(a+c)*E - 2*E^2) :
    (E + a - b)^2 + (E + b - c)^2 = 4*E*a := by
  have hid : (E + a - b)^2 + (E + b - c)^2 - 4*E*a =
      (a-b)^2 + (b-c)^2 - (2*(a+c)*E - 2*E^2) := by grind
  rw [h] at hid
  omega

theorem kiteShift (s t U N : Int) (h1 : U + 2*N = s+t) :
    (U*(s-t))^2 - (U*(U+2*N))*(U*(U+2*N)-4) =
      4*U*((s+t)-U*s*t) := by
  rw [h1]
  grind

theorem shiftedKiteToTriangle (X V : Int) :
    (X*V)^2 -(X^2-4)*X^2*(X^2-8) = X^2*(V^2-(X^2-4)*(X^2-8)) := by
  grind

#print axioms cornerDiff
#print axioms rootOffset
#print axioms kiteShift
#print axioms shiftedKiteToTriangle

end MidsquareBridge
