import Std
set_option autoImplicit false

namespace ProductMatchingCycles

-- Ring identities are written without division. The graph proof supplies
-- positivity and performs real division, differentiation, and integration.
theorem fixedPointForms (q t l : Int)
    (h : l * l = l - (q - 1) * t) :
    l - q*t = l*l-t ∧ l*l-(q-1)*t=l*(2*l-1) := by
  grind

theorem derivativeNumerator (q t l dl : Int) :
    2*(q-1)*dl*(l*l-t)+(2-q)*l*(2*l*dl-1)+q*l =
    2*dl*(l*l-(q-1)*t)+2*(q-1)*l := by
  grind

theorem cavityGainDenominator (s l k u : Int)
    (h1 : 0 ≤ k) (hs : 0 ≤ s)
    (hl : l ≤ s) (hk : k ≤ s) (hu : 0 ≤ u) :
    u*l*k ≤ u*s*s := by
  have a := Int.mul_nonneg (show 0 ≤ s-l by omega) h1
  have b := Int.mul_nonneg hs (show 0 ≤ s-k by omega)
  have e : (s-l)*k+s*(s-k) = s*s-l*k := by grind
  have c : 0 ≤ s*s-l*k := by omega
  have d := Int.mul_nonneg hu c
  have f : u*(s*s-l*k)=u*s*s-u*l*k := by grind
  omega

theorem budgetProductStep (s z a x : Int)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxs : x ≤ s) (hz : s-a ≤ z) :
    s*(s-a-x) ≤ z*(s-x) := by
  have p := Int.mul_nonneg (show 0 ≤ z-(s-a) by omega)
    (show 0 ≤ s-x by omega)
  have q := Int.mul_nonneg ha hx
  have h : (z-(s-a))*(s-x)+a*x = z*(s-x)-s*(s-a-x) := by grind
  omega

theorem bernoulliLinear (q : Int) (hq : 3 ≤ q) :
    2*q*q*(10*q-7) ≤ (10*q)*(q-1)*(2*q+1) := by
  have p := Int.mul_nonneg (show 0 ≤ 2*q by omega) (show 0 ≤ 2*q-5 by omega)
  have e : (10*q)*(q-1)*(2*q+1)-2*q*q*(10*q-7)=2*q*(2*q-5) := by grind
  omega

theorem q3Comparison : 27 * 23^2 < (16:Nat) * 30^2 := by decide
theorem cubicFactor : (2:Nat) * 10^3 < 13^3 := by decide
theorem q4Base : (27:Nat)^2*2*512=729*32^2 := by decide
theorem literalFixture :
    (57568:Nat)*57220 = 3294040960 ∧ 2*8^9 < 3294040960 := by decide

#print axioms fixedPointForms
#print axioms derivativeNumerator
#print axioms cavityGainDenominator
#print axioms budgetProductStep
#print axioms bernoulliLinear
#print axioms q3Comparison
#print axioms cubicFactor
#print axioms q4Base
#print axioms literalFixture

end ProductMatchingCycles
