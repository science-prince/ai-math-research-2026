
namespace CubicDiscreteLogBounds

open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

structure LogLaws (log : E→E) : Prop where
  one : log 1=0
  multiply : ∀ x y,0<x→0<y→log (x*y)=log x+log y
  monotone : ∀ x y,0<x→x≤y→log x≤log y
  sub_one_upper : ∀ x,0<x→log x≤x-1

theorem log_inverse (log : E→E) (h : LogLaws log) (x : E) (x0 : 0<x) :
    log x⁻¹= -(log x) := by
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have s := h.multiply x x⁻¹ x0 (Field.IsOrdered.inv_pos_iff.mpr x0)
  rw [c,h.one] at s
  grind only

theorem log_quotient (log : E→E) (h : LogLaws log) (x y : E) (x0 : 0<x) (y0 : 0<y) :
    log (x*y⁻¹)=log x-log y := by
  rw [h.multiply x y⁻¹ x0 (Field.IsOrdered.inv_pos_iff.mpr y0),log_inverse log h y y0]
  grind only

theorem log_line_upper (log : E→E) (h : LogLaws log) (x y : E) (x0 : 0<x) (y0 : 0<y) :
    log x≤log y+(x-y)*y⁻¹ := by
  have t := h.sub_one_upper (x*y⁻¹)
    (OrderedRing.mul_pos x0 (Field.IsOrdered.inv_pos_iff.mpr y0))
  rw [log_quotient log h x y x0 y0] at t
  have cy := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  grind only

theorem log_ratio_upper_from_one (log : E→E) (h : LogLaws log)
    (x y : E) (y0 : 0<y) (yx : y≤x) (logy : 1≤log y) :
    log x≤(x*y⁻¹)*log y := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cy := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have kpos := OrderedRing.mul_nonneg (by grind only : 0≤x-y)
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr y0))
  have e := OrderedRing.mul_le_mul_of_nonneg_left logy kpos
  rw [Semiring.mul_one] at e
  have v := OrderedAdd.add_le_add (IsPreorder.le_refl (log y)) e
  have w : log y+(x-y)*y⁻¹*log y=(x*y⁻¹)*log y := by
    clear t e v kpos h
    grind only
  rw [w] at v
  exact IsPreorder.le_trans _ _ _ t v

theorem log_ratio_monotone_tail (log : E→E) (h : LogLaws log) (x y : E)
    (y0 : 0<y) (yx : y≤x) (logy : 1≤log y) :
    log x*x⁻¹≤log y*y⁻¹ := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_ratio_upper_from_one log h x y y0 yx logy
  have b := OrderedRing.mul_le_mul_of_nonneg_right t
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr x0))
  have cx := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have e : x*y⁻¹*log y*x⁻¹=log y*y⁻¹ := by
    calc
      x*y⁻¹*log y*x⁻¹ = (x*x⁻¹)*(log y*y⁻¹) := by grind only
      _ = _ := by rw [cx,Semiring.one_mul]
  rwa [e] at b

theorem two_log_upper_from_anchor (log : E→E) (h : LogLaws log) (x y : E)
    (y2 : 2<y) (yx : y≤x) (base : 2*log y<y) :
    2*log x<x := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have htwo : (0:E)<2 := by grind only
  have y0 : 0<y := Preorder.lt_trans htwo y2
  have x0 : 0<x := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cv := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have e := OrderedRing.mul_lt_mul_of_pos_right y2 (Field.IsOrdered.inv_pos_iff.mpr y0)
  rw [cv] at e
  have e2 := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt e) (by grind only : 0≤x-y)
  grind only

theorem log_positive_perturbation_lower (log : E→E) (h : LogLaws log) (x : E) (x0 : 0≤x) :
    x*(1+x)⁻¹≤log (1+x) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have a : 0<(1:E)+x := by grind only
  have t := h.sub_one_upper ((1+x)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr a)
  rw [log_inverse log h (1+x) a] at t
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt a)
  grind only

def potential (log : E→E) (x : E) : E :=
  ((2:E)⁻¹*x*x)*log x-(4:E)⁻¹*x*x

/-- Direct finite-step proof of the integral comparison for x log x. -/
theorem potential_increment_sharp (log : E→E) (h : LogLaws log) (x : E) (x1 : 1≤x) :
    potential log (x+1)-potential log x≤(x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have x0 :0<x := Preorder.lt_of_lt_of_le one x1
  have y0 : 0<x+1 := by grind only
  have y1 : (1:E)≤x+1 := by grind only
  have two0 : (0:E)<2 := by grind only
  have four0 : (0:E)<4 := by grind only
  have ti := Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have fi := Field.mul_inv_cancel (Preorder.ne_of_gt four0)
  have xi := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have eq : potential log (x+1)-potential log x=
      (x+((2:E)⁻¹))*log (x+1)+
      (((2:E)⁻¹*x*x)*(log (x+1)-log x))-
      ((2*x+1)*(4:E)⁻¹) := by unfold potential; grind only
  rw [eq]
  have lelog := log_line_upper log h (x+1) x y0 x0
  have d : log (x+1)-log x≤x⁻¹ := by grind only
  have nn : 0≤(2:E)⁻¹*x*x := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr two0)) (Preorder.le_of_lt x0))
    (Preorder.le_of_lt x0)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left d nn
  have hA := OrderedAdd.add_le_add (IsPreorder.le_refl ((x+((2:E)⁻¹))*log (x+1))) bound
  have hB := OrderedAdd.add_le_add hA (IsPreorder.le_refl (-((2*x+1)*(4:E)⁻¹)))
  have hD : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) =
      (x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by grind only
  have hB' : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*(log (x+1)-log x)-((2*x+1)*(4:E)⁻¹) ≤
      (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) := by
    simpa only [Ring.sub_eq_add_neg] using hB
  rwa [hD] at hB'

theorem potential_increment_le (log : E→E) (h : LogLaws log) (x : E) (x1 : 1≤x) :
    potential log (x+1)-potential log x≤(x+1)*log (x+1) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have y1 : (1:E)≤x+1 := by grind only
  have ly := h.monotone 1 (x+1) one y1
  rw [h.one] at ly
  have two0 : (0:E)<2 := by grind only
  have four0 : (0:E)<4 := by grind only
  have ti := Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have invfour : (0:E)≤(4:E)⁻¹ := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr four0)
  have half : (2:E)⁻¹≤1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left two0).mp
    rw [ti,Semiring.mul_one]
    grind only
  have z := OrderedRing.mul_le_mul_of_nonneg_right (show x+(2:E)⁻¹≤x+1 by grind only) ly
  have t := potential_increment_sharp log h x x1
  grind only

#print axioms log_inverse
#print axioms log_quotient
#print axioms log_line_upper
#print axioms log_ratio_upper_from_one
#print axioms log_ratio_monotone_tail
#print axioms two_log_upper_from_anchor
#print axioms log_positive_perturbation_lower
#print axioms potential_increment_sharp
#print axioms potential_increment_le

end CubicDiscreteLogBounds
