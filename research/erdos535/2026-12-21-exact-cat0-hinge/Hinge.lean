import Std

/-! Scalar arithmetic only. The CAT(0) interpolation and gluing are paper inputs. -/
namespace FourSiteHinge

theorem sq_nonnegative (x : Rat) : 0 ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · exact Rat.pow_nonneg hx
  · have hneg : 0 ≤ -x := by grind
    have ht : 0 ≤ (-x)^2 := Rat.pow_nonneg hneg
    have he : (-x)^2 = x^2 := by grind
    simpa only [he] using ht

theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  have h₁ : 0 ≤ y-x := by grind
  have h₂ : 0 ≤ y+x := by grind
  have h₃ := Rat.mul_nonneg h₁ h₂
  have hid : (y-x)*(y+x) = y^2-x^2 := by grind
  rw [hid] at h₃
  grind

theorem weighted_identity (l x y : Rat) :
    (1-l)*x^2+l*y^2-l*(1-l)*(x+y)^2 = ((1-l)*x-l*y)^2 := by grind

theorem weighted_saturation (l x y : Rat) (h : l*(x+y)=x) :
    (1-l)*x^2+l*y^2=l*(1-l)*(x+y)^2 := by
  have hid := weighted_identity l x y
  have hz : (1-l)*x-l*y = 0 := by grind
  rw [hz] at hid
  grind

def lhs (a b t l : Rat) := t*(1-t)*a^2+l*(1-l)*b^2
def rhs (p q r s t l : Rat) :=
  (1-t)*((1-l)*p^2+l*s^2)+t*((1-l)*q^2+l*r^2)

theorem weighted_hinge_of_comparison (p q r s a b t l x y : Rat)
    (hl : 0 ≤ l) (hu : l ≤ 1) (hb : 0 ≤ b) (hbxy : b ≤ x+y)
    (hx : x^2 ≤ (1-t)*p^2+t*q^2-t*(1-t)*a^2)
    (hy : y^2 ≤ (1-t)*s^2+t*r^2-t*(1-t)*a^2) :
    lhs a b t l ≤ rhs p q r s t l := by
  have hll : 0 ≤ 1-l := by grind
  have hmul := Rat.mul_nonneg hl hll
  have hab := sq_mono hb hbxy
  have hbc : 0 ≤ (x+y)^2-b^2 := by grind
  have hbc' := Rat.mul_nonneg hmul hbc
  have hx₀ : 0 ≤ (1-t)*p^2+t*q^2-t*(1-t)*a^2-x^2 := by grind
  have hy₀ : 0 ≤ (1-t)*s^2+t*r^2-t*(1-t)*a^2-y^2 := by grind
  have hx₁ := Rat.mul_nonneg hll hx₀
  have hy₁ := Rat.mul_nonneg hl hy₀
  have hi := weighted_identity l x y
  have hs := sq_nonnegative ((1-l)*x-l*y)
  unfold lhs rhs
  grind

def tri (a b c : Nat) : Bool := a<b+c && b<a+c && c<a+b
def older (p q r s a b : Nat) : Bool :=
  let I := p^2+r^2; let J := q^2+s^2; let K := a^2+b^2
  let X := p*r; let Y := q*s; let Z := a*b
  tri p q a && tri q r b && tri r s a && tri s p b &&
  tri X Y Z && I<J+2*Z && I<K+2*Y && J<I+2*Z &&
  J<K+2*X && K<I+2*Y && K<J+2*X

def mid (p q r s a b : Nat) : Bool :=
  let X := 2*(p^2+q^2)-a^2
  let Y := 2*(s^2+r^2)-a^2
  let positivePart := 4*b^2-X-Y
  positivePart^2≤4*X*Y

theorem fixture_old_tests : older 2 4 7 8 5 9 = true := by decide

theorem fixture_every_base_midpoint :
    mid 5 4 9 8 2 7 = true ∧ mid 2 5 7 9 4 8 = true ∧
    mid 5 8 9 4 7 2 = true ∧ mid 2 9 7 5 8 4 = true ∧
    mid 2 4 7 8 5 9 = true ∧ mid 2 8 7 4 9 5 = true := by decide

theorem fixture_weighted_gap :
    lhs 5 9 (1/3) (1/5)=4166/225 ∧
    rhs 2 4 7 8 (1/3) (1/5)=91/5 ∧
    lhs 5 9 (1/3) (1/5)-rhs 2 4 7 8 (1/3) (1/5)=71/225 ∧
    rhs 2 4 7 8 (1/3) (1/5)<lhs 5 9 (1/3) (1/5) := by unfold lhs rhs; grind

theorem kite_arithmetic :
    ((7^2+15^2-20^2)/(2*7) : Rat) = -9 ∧
    ((15^2-(-9)^2) : Rat)=12^2 ∧
    (7+2*12 : Nat)<15+20 ∧ 15+20<(7+2*15 : Nat) := by grind

#print axioms weighted_hinge_of_comparison
#print axioms weighted_saturation
#print axioms fixture_old_tests
#print axioms fixture_every_base_midpoint
#print axioms fixture_weighted_gap
#print axioms kite_arithmetic

end FourSiteHinge
