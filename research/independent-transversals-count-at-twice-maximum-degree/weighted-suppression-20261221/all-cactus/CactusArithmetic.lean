import Std

namespace CactusArithmetic

theorem penultimate_compensation (a r : Rat)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (h1 : r ≤ 1) :
    2*(1-a) ≤ (1+r)*(2-a-r) := by
  have H : 0 ≤ (a+r)*(1-r) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem triangle_marked_integrand (R q k : Rat)
    (hR : 1 ≤ R) (q0 : 0 ≤ q) (qk : q ≤ k) (k1 : k ≤ 1) :
    R-(2-R)*q ≤ (1+k)*(R-q) := by
  have A : 0 ≤ q*(1-q) := Rat.mul_nonneg q0 (by grind)
  have B : 0 ≤ (k-q)*(R-q) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem triangle_marked_aggregate (alpha beta Ql : Rat)
    (b0 : 0 ≤ beta) (s1 : alpha+beta ≤ 1) (hq : Ql ≤ 2-beta) (b1 : beta ≤ 1) :
    2-(alpha+beta) ≤ (2-alpha)*(2-beta)-beta*Ql := by
  have H := Rat.mul_le_mul_of_nonneg_left hq b0
  have K : 0 ≤ (2-alpha-beta)*(1-beta) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem bare_branch_curve (s : Rat) (h : s ≤ 1) :
    (3/4)*(2-s) ≤ (2-s/2)*(1-s/2) := by
  have H : 0 ≤ (1-s)*(2-s) := Rat.mul_nonneg (by grind) (by grind)
  have M := Rat.mul_le_mul_of_nonneg_left H (show 0 ≤ (1/4:Rat) by grind)
  grind

end CactusArithmetic

#print axioms CactusArithmetic.penultimate_compensation
#print axioms CactusArithmetic.triangle_marked_integrand
#print axioms CactusArithmetic.triangle_marked_aggregate
#print axioms CactusArithmetic.bare_branch_curve
