import Std
set_option autoImplicit false
namespace AlternatingCore

theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hx : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hx hx
    have he : (-x)*(-x)=x*x := by grind
    omega

theorem smallCell (d r : Int) :
    (d-r)^2+r*(d-r)=d*(d-r) := by grind

theorem largeCell (d r : Int) :
    (d-r)^2+(2*d-r)*(r-d)=d*(r-d) := by grind

theorem diagonalStep (d r z b : Int) (hd : 0 ≤ d)
    (h₁ : d-r ≤ z) (h₂ : r-d ≤ z)
    (hb : (d-r)^2+b=d*z) :
    d*(2*d-r) ≤ (2*d-r)^2+b ∧ d*r ≤ r^2+b := by
  have q₁ := Int.mul_nonneg hd (show 0 ≤ z+(d-r) by omega)
  have q₂ := Int.mul_nonneg hd (show 0 ≤ z+(r-d) by omega)
  have e₁ : (2*d-r)^2+b-d*(2*d-r)=d*(z+(d-r)) := by grind
  have e₂ : r^2+b-d*r=d*(z+(r-d)) := by grind
  omega

theorem oneDirectIdentity (d x y z : Int) (hs : x+y+z=2*d) :
    2*(x*(2*d-y)*(2*d-z)+y^2*(2*d-z)+z^2*(2*d-y)) -
    (4*d^3 + x^2*(d+x)) = (3*d-x)*(y-z)^2 := by grind

theorem oneDirectLower (d x y z : Int) (hs : x+y+z=2*d)
    (hx : x ≤ 2*d) (hd : 0 ≤ d) :
    4*d^3+x^2*(d+x) ≤ 2*(x*(2*d-y)*(2*d-z)+y^2*(2*d-z)+z^2*(2*d-y)) := by
  have h := Int.mul_nonneg (show 0 ≤ 3*d-x by omega) (sqNonneg (y-z))
  have he := oneDirectIdentity d x y z hs
  have he' : (y-z)^2=(y-z)*(y-z) := by grind
  rw [he'] at he
  omega

theorem schurSorted (x y z : Int) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    x^3+y^3+z^3+3*x*y*z ≥
      x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y := by
  have h₁ := Int.mul_nonneg (sqNonneg (x-y))
    (show 0 ≤ x+y-z by omega)
  have h₂ := Int.mul_nonneg (Int.mul_nonneg hz (show 0 ≤ x-z by omega))
    (show 0 ≤ y-z by omega)
  have e : x^3+y^3+z^3+3*x*y*z -
      (x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y) =
      (x-y)*(x-y)*(x+y-z)+z*(x-z)*(y-z) := by grind
  omega

theorem cubeMean (x y z : Int) (h : 0 ≤ x+y+z) :
    3*x*y*z ≤ x^3+y^3+z^3 := by
  have h₁ := sqNonneg (x-y)
  have h₂ := sqNonneg (x-z)
  have h₃ := sqNonneg (y-z)
  have hm := Int.mul_nonneg h (show 0 ≤ (x-y)*(x-y)+(x-z)*(x-z)+(y-z)*(y-z) by omega)
  have e : 2*(x^3+y^3+z^3-3*x*y*z) =
      (x+y+z)*((x-y)*(x-y)+(x-z)*(x-z)+(y-z)*(y-z)) := by grind
  omega

theorem cubicSorted (x y z : Int) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    4*(x+y+z)^3 ≤ 27*(x^3+y^3+z^3+x*y*z) := by
  have h₁ := schurSorted x y z hz hzy hyx
  have h₂ := cubeMean x y z (show 0 ≤ x+y+z by omega)
  have e : 27*(x^3+y^3+z^3+x*y*z)-4*(x+y+z)^3 =
      12*(x^3+y^3+z^3+3*x*y*z-(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y))
          +11*(x^3+y^3+z^3-3*x*y*z) := by grind
  omega

theorem directThreeLongScalar (d x : Int) :
    108*d^2*x^2 + 36*d*x*(2*d-x)^2 + ((8*d-2*x)*(2*d-x)^3) =
      64*d^4+32*d^3*x+36*d^2*x^2+16*d*x^3+2*x^4 := by grind

#print axioms smallCell
#print axioms largeCell
#print axioms diagonalStep
#print axioms oneDirectIdentity
#print axioms oneDirectLower
#print axioms schurSorted
#print axioms cubeMean
#print axioms cubicSorted
#print axioms directThreeLongScalar
end AlternatingCore
