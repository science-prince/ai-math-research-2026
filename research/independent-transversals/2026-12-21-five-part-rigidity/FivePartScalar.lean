import Std
namespace FivePartScalar
theorem complementProduct (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ 1) (hs' : s ≤ 1) : (2-r-s)/2 ≤ 1-r*s := by
  have a : 0 ≤ r*(1-s) := Rat.mul_nonneg hr (by grind)
  have b : 0 ≤ s*(1-r) := Rat.mul_nonneg hs (by grind)
  grind
theorem cMinusHeavy (p : Rat) :
    -1/16 ≤ 4*p^2 - p - max 0 (p-1/4) := by
  have i : 0 ≤ (p-1/8)*(p-1/8) := by
    by_cases h : 0 ≤ p-1/8
    · exact Rat.mul_nonneg h h
    · have x : 0 ≤ -(p-1/8) := by grind
      have y := Rat.mul_nonneg x x
      grind
  have j : 0 ≤ (p-1/4)*(p-1/4) := by
    by_cases h : 0 ≤ p-1/4
    · exact Rat.mul_nonneg h h
    · have x : 0 ≤ -(p-1/4) := by grind
      have y := Rat.mul_nonneg x x
      grind
  by_cases h : p ≤ 1/4
  · have z : max 0 (p-1/4) = 0 := by grind
    rw [z]
    grind
  · have z : max 0 (p-1/4) = p-1/4 := by grind
    rw [z]
    grind
theorem heavyStrict (p : Rat) (h : 1/4 < p) :
    p-1/4 < 4*p^2-p := by
  have h' : 0 < p-1/4 := by grind
  have s : 0 < (p-1/4)*(p-1/4) := Rat.mul_pos h' h'
  grind
theorem budgetLow (c w : Rat) (hc : 0 ≤ c) (hw : w ≤ 9/56) :
    (56/3)*c*w ≤ 3*c := by
  have h' : 0 ≤ 9/56-w := by grind
  have s := Rat.mul_nonneg hc h'
  grind
theorem budgetHigh (c C v : Rat) (hc : c ≤ 1/2) (hC : 15/112 < C-c)
    (hv : v ≤ (3/16)*c) : (56/3)*v < 3*C := by grind
theorem extraAbove (w : Rat) (hw : 9/56 < w) :
    15/112 < 2*w-3/16 := by grind
theorem fiveIdentity (a : Rat) :
    1-11*a/8+a^2/2-1/16 = (5-4*a)*(3-2*a)/16 := by grind
theorem ratioIdentity (a : Rat) :
    20-31*a+12*a^2 = (5-4*a)*(4-3*a) := by grind
theorem lowStrict (a : Rat) (ha : a < 5/4) :
    1/16 < 1-11*a/8+a^2/2 := by
  have h : 0 < 5-4*a := by grind
  have h' : 0 < 3-2*a := by grind
  have s := Rat.mul_pos h h'
  grind
#print axioms complementProduct
#print axioms cMinusHeavy
#print axioms heavyStrict
#print axioms budgetLow
#print axioms budgetHigh
#print axioms extraAbove
#print axioms fiveIdentity
#print axioms ratioIdentity
#print axioms lowStrict
end FivePartScalar