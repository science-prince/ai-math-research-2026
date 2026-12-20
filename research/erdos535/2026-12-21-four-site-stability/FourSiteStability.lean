import Std

/-! Exact rational arithmetic for extremal four-site wire metrics.
The abstract scalar inputs are consequences of CAT(0) geometry; this file
does not construct a four-party tensor spectrum or prove the stock H1. -/
namespace FourSiteStability

theorem sq_nonneg (x : Rat) : 0 ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · exact Rat.pow_nonneg hx
  · have hneg : 0 ≤ -x := by grind
    have ht : 0 ≤ (-x)^2 := Rat.pow_nonneg hneg
    have he : (-x)^2 = x^2 := by grind
    simpa only [he] using ht

theorem sq_zero {x : Rat} (h : x^2 = 0) : x = 0 := by
  have hmul : x*x = 0 := by grind
  rcases Rat.mul_eq_zero.mp hmul with hh | hh <;> exact hh

theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  have h₁ : 0 ≤ y-x := by grind
  have h₂ : 0 ≤ y+x := by grind
  have h₃ := Rat.mul_nonneg h₁ h₂
  have hid : (y-x)*(y+x) = y^2-x^2 := by grind
  rw [hid] at h₃
  grind

theorem average_resh (a b p q r s : Rat)
    (h₁ : a^2+b^2 ≤ p^2+r^2+2*q*s)
    (h₂ : a^2+b^2 ≤ q^2+s^2+2*p*r) :
    2*(a^2+b^2) ≤ (p+r)^2 + (q+s)^2 := by
  have he : (p+r)^2 + (q+s)^2 = p^2+r^2+2*q*s + (q^2+s^2+2*p*r) := by grind
  rw [he]
  grind

def e (a b m : Rat) := 2*m^2 - (a+b)^2
def shapeA (a b : Rat) := (a-b)^2
def shapeD (p q r s m : Rat) := 2*m^2 - (p+r)^2 - (q+s)^2
def shapeC (a b p q r s : Rat) := (p+r)^2+(q+s)^2-2*(a^2+b^2)
def shapeB (p q r s : Rat) := (p-r)^2+(q-s)^2
def shapeP (a b p q r s : Rat) := p*r+q*s-a*b

theorem budgetA (a b p q r s m : Rat) :
    e a b m = shapeA a b + shapeD p q r s m + shapeC a b p q r s := by
  unfold e shapeA shapeD shapeC
  grind

theorem budgetB (a b p q r s : Rat) :
    shapeB p q r s+4*shapeP a b p q r s =
      shapeC a b p q r s+2*shapeA a b := by
  unfold shapeA shapeB shapeC shapeP
  grind

theorem stability_budgets (a b p q r s m : Rat)
    (hneX : 0 ≤ p+r) (hneY : 0 ≤ q+s)
    (hX : p+r ≤ m) (hY : q+s ≤ m)
    (hC : 2*(a^2+b^2) ≤ (p+r)^2+(q+s)^2)
    (hP : a*b ≤ p*r+q*s) :
    0 ≤ e a b m ∧
    shapeA a b ≤ e a b m ∧ shapeD p q r s m ≤ e a b m ∧
    shapeB p q r s ≤ 2*e a b m ∧
    (m^2-(p+r)^2 ≤ e a b m ∧ m^2-(q+s)^2 ≤ e a b m) := by
  have X := sq_mono hneX hX
  have Y := sq_mono hneY hY
  have e1 := budgetA a b p q r s m
  have e2 := budgetB a b p q r s
  have ha : 0 ≤ shapeA a b := sq_nonneg _
  have hd : 0 ≤ shapeD p q r s m := by unfold shapeD; grind
  have hc : 0 ≤ shapeC a b p q r s := by unfold shapeC; grind
  have hp : 0 ≤ shapeP a b p q r s := by unfold shapeP; grind
  have dX : m^2-(p+r)^2 ≤ shapeD p q r s m := by unfold shapeD; grind
  have dY : m^2-(q+s)^2 ≤ shapeD p q r s m := by unfold shapeD; grind
  repeat' apply And.intro
  all_goals grind

theorem equal_diff {x y : Rat} (h : (x-y)^2 = 0) : x=y := by
  have := sq_zero h
  grind

theorem equal_at_cap {x m : Rat} (hx : 0 ≤ x) (hxm : x≤m)
    (h : m^2-x^2≤0) : x=m := by
  have hs : 0 ≤ m-x := by grind
  have mul := Rat.mul_nonneg hs hx
  have hh : (x-m)^2=(m^2-x^2)-2*((m-x)*x) := by grind
  have q : (x-m)^2≤0 := by rw [hh]; grind
  exact equal_diff (Rat.le_antisymm q (sq_nonneg _))

theorem separate_zero {u v : Rat} (hneU : 0≤u) (hneV : 0≤v)
    (h : u+v≤0) : u=0 ∧ v=0 := by grind

theorem rigidity (a b p q r s m : Rat)
    (hneX : 0 ≤ p+r) (hneY : 0 ≤ q+s)
    (hX : p+r ≤ m) (hY : q+s ≤ m)
    (hC : 2*(a^2+b^2) ≤ (p+r)^2+(q+s)^2)
    (hP : a*b ≤ p*r+q*s)
    (hE : e a b m = 0) :
    a=b ∧ p=r ∧ q=s ∧ p+r=m ∧ q+s=m := by
  obtain ⟨_,hA,_,hB,hXL,hYL⟩ := stability_budgets a b p q r s m hneX hneY hX hY hC hP
  rw [hE] at hA hB hXL hYL
  have ha : (a-b)^2 ≤ 0 := hA
  have hh : (p-r)^2+(q-s)^2 ≤ 0 := by simpa only [shapeB, Rat.mul_zero] using hB
  obtain ⟨hp,hq⟩ := separate_zero (sq_nonneg (p-r)) (sq_nonneg (q-s)) hh
  exact ⟨equal_diff (Rat.le_antisymm ha (sq_nonneg _)), equal_diff hp, equal_diff hq,
    equal_at_cap hneX hX hXL, equal_at_cap hneY hY hYL⟩

def strictTri (a b c : Nat) : Prop := a < b+c ∧ b < a+c ∧ c < a+b
instance (a b c : Nat) : Decidable (strictTri a b c) := by
  unfold strictTri
  infer_instance
def strictFour (x y z : Nat) : Prop := x<y+z ∧ y<x+z ∧ z<x+y
instance (x y z : Nat) : Decidable (strictFour x y z) := by
  unfold strictFour
  infer_instance

theorem strict_but_nonspectral_fixture :
    strictTri 7 6 10 ∧ strictTri 7 4 10 ∧
    strictTri 7 4 7 ∧ strictTri 6 7 7 ∧
    strictFour (10^2+7^2) (7^2+7^2) (6^2+4^2) ∧
    strictFour (10*7) (7*7) (6*4) ∧
    2*(10^2+7^2) > (7+7)^2+(6+4)^2 := by decide

theorem rhombus_defect (a b m : Rat) (h : a^2+b^2=m^2) :
    e a b m = (a-b)^2 := by unfold e; grind

theorem shifted_square_side_diff (t : Rat) :
    2*(4*(1+t^2)) - 8 = 2*((1+t)-(1-t))^2 := by grind

#print axioms stability_budgets
#print axioms rigidity
#print axioms strict_but_nonspectral_fixture
#print axioms rhombus_defect
#print axioms shifted_square_side_diff
end FourSiteStability
