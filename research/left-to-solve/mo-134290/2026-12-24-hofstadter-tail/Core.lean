import Lean

set_option autoImplicit false
set_option warningAsError true

namespace WholeLineQ

/-- The exact cancellation when f(t) = t/2 + r(t), with shifts s and 2*s. -/
theorem affineBalance (s t r r1 r2 v1 v2 : Rat)
    (h : t/2 + r =
      (t/2 + s/2 - r1)/2 + v1 + ((t/2 + s - r2)/2 + v2)) :
    r + (r1+r2)/2 = 3*s/4 + v1+v2 := by
  grind

theorem affineToll (s r r1 r2 v1 v2 : Rat)
    (h : r + (r1+r2)/2 = 3*s/4 + v1+v2) :
    r = 3*s/8 + (v1+v2)/2 - (r1-r+(r2-r))/4 := by
  grind

/-- Each predecessor at a normalized attained maximum. -/
theorem firstLevel (a b : Rat) (h : 1 ≤ (27/50 : Rat)*(a+b))
    (hb : b ≤ 1) : (23/27 : Rat) ≤ a := by
  grind

/-- Each predecessor of either first-level point. -/
theorem secondLevel (d a b : Rat) (hd : (23/27 : Rat) ≤ d)
    (h : d ≤ (27/50 : Rat)*(a+b)) (hb : b ≤ 1) :
    (421/729 : Rat) ≤ a := by
  grind

theorem distancesFit :
    ((1+(27/50 : Rat))*(3/8) ≤ 421/729) ∧
    ((1+(27/50 : Rat))*(1/2) ≤ 23/27) ∧ (1/2 : Rat) ≤ 421/729 := by
  constructor
  · grind
  · constructor <;> grind

/-- If both incoming signs agree, move 3/8 in that sign's direction. -/
theorem noSameSignNumeric (d a1 a2 v1 v2 : Rat)
    (hd : (23/27 : Rat) ≤ d) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hv1 : d-(27/50 : Rat)*(a1-3/8) ≤ v1)
    (hv2 : d-(27/50 : Rat)*(a2-3/8) ≤ v2)
    (hcap : v1+v2 ≤ 1) : False := by
  grind

/-- One of the two inward-pointing signed slopes saturates up to a deficit. -/
theorem slopeDeficits (d a b u v : Rat) (h : u+v=d)
    (hu : d-(27/50 : Rat)*a ≤ u) (hv : d-(27/50 : Rat)*b ≤ v)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    0 ≤ (27/50 : Rat)*a-d+u ∧
      (27/50 : Rat)*a-d+u ≤ 2*(27/50 : Rat)-d := by
  constructor <;> grind

theorem insideSlope (d a u w t : Rat)
    (h : w ≤ u+(27/50 : Rat)*(a-t)) :
    d-w ≥ (27/50 : Rat)*t - ((27/50 : Rat)*a-d+u) := by
  grind

/-- Mixed signs at a maximum force the value at t=1/2 to exceed 1. -/
theorem mixedOvershoot (a b ap bp e u v : Rat)
    (hmass : 1 ≤ (27/50 : Rat)*(a+b))
    (he : e ≤ 2*(27/50 : Rat)-1)
    (ha : (27/50 : Rat)*(1/2)-2*(27/50 : Rat)+a ≤ a-ap)
    (hb : (27/50 : Rat)*(1/2)-2*(27/50 : Rat)+b ≤ b-bp)
    (hu : 1-(27/50 : Rat)*(ap-1/2) ≤ u)
    (hv : (27/50 : Rat)*a-e-(27/50 : Rat)*(bp+1/2-b) ≤ v) :
    (1+(113/2500 : Rat)) ≤ u+v := by
  grind

/-- Adding the Lipschitz cones from the two ends of the inverse-fundamental interval. -/
theorem coneSum (L b q v u k : Rat) (hL : L ≤ 1) (hb : 0 ≤ b)
    (hp : k - L*u ≤ v) (hq : q - L*(b-u) ≤ v) (hqb : q=b) :
    k ≤ 2*v := by
  have ht : L*b ≤ b := by
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hL hb
  grind

theorem inverseDefect (x y q p : Rat) (h : x=y+q) :
    (x-2*q)-(y-2*p)=2*p-q := by
  grind

theorem forwardApprox (v w u p A B : Rat) (h : v=u+w)
    (hpu : -A ≤ u-p ∧ u-p ≤ A) (hqw : -B ≤ w-p ∧ w-p ≤ B)
    :
    -(A+B) ≤ v-2*p ∧ v-2*p ≤ A+B := by
  constructor <;> grind

end WholeLineQ

#print axioms WholeLineQ.affineBalance
#print axioms WholeLineQ.affineToll
#print axioms WholeLineQ.firstLevel
#print axioms WholeLineQ.secondLevel
#print axioms WholeLineQ.distancesFit
#print axioms WholeLineQ.noSameSignNumeric
#print axioms WholeLineQ.slopeDeficits
#print axioms WholeLineQ.insideSlope
#print axioms WholeLineQ.mixedOvershoot
#print axioms WholeLineQ.coneSum
#print axioms WholeLineQ.inverseDefect
#print axioms WholeLineQ.forwardApprox
