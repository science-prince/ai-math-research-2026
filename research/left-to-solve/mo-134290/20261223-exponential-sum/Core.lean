import Lean
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace QExponential

def inner (f : Rat → Rat) (j x : Rat) : Rat := x - f (x - j)
def affine (a b x : Rat) : Rat := a*x+b

/-- Polynomial part plus an arbitrary remainder inserted at the two shifts. -/
theorem affine_survivor (a b x u v : Rat) :
    affine a b (x - affine a b (x-1) - u) +
    affine a b (x - affine a b (x-2) - v) =
    2*a*(1-a)*x + (3*a*a + 2*(1-a)*b) - a*(u+v) := by
  unfold affine
  grind

/-- Ordered pole centers play no role in this coefficient comparison. -/
theorem affine_coefficients_zero {a b : Rat}
    (h₁ : a = 2*a*(1-a)) (h₀ : b = 3*a*a+2*(1-a)*b) :
    a = 0 ∧ b = 0 := by
  grind

/-- The leading mode in the equality of two shifted linear phases. -/
theorem leading_scalar_eq {u v q A : Rat}
    (h : u*q*A = v*q*q*A) (hq : q ≠ 0) (hA : A ≠ 0) :
    u = v*q := by grind

/-- The accompanying full coefficient function is exactly shift periodic. -/
theorem entire_shift_lock {u v q A : Rat} {L R : Rat → Rat}
    (hu : u ≠ 0) (hq : q ≠ 0) (hA : A ≠ 0)
    (hlead : u*q*A = v*q*q*A)
    (h : ∀ x : Rat, u*q*L x = v*q*q*R x) :
    L = R := by
  have heq := leading_scalar_eq hlead hq hA
  funext x
  have hx := h x
  grind

/-- Under translation the leading coefficient stays fixed and the
    next coefficient is b - n*s*a. The actual extraction is on paper. -/
def shiftedSecond (n a b s : Rat) : Rat := b-n*s*a

theorem shifted_second_gap (n a b : Rat) :
    shiftedSecond n a b 1 - shiftedSecond n a b 2 = n*a := by
  unfold shiftedSecond
  grind

theorem shifted_second_ne {n a b : Rat} (hn : n ≠ 0) (ha : a ≠ 0) :
    shiftedSecond n a b 1 ≠ shiftedSecond n a b 2 := by
  intro h
  have hgap := shifted_second_gap n a b
  grind

/-- For a nonlinear polynomial P with nonzero leading coefficient a,
    u(x-P(x-1))-v(x-P(x-2)) cannot have both top coefficients zero.
    The list of arithmetic hypotheses is precisely the two-coefficient
    projection of a constant polynomial difference in degree at least two. -/
theorem nonlinear_pair_contradiction {n a b u v : Rat}
    (hn : n ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0)
    (hlead : -u*a+v*a = 0)
    (hnext : -u*shiftedSecond n a b 1+v*shiftedSecond n a b 2 = 0) :
    False := by
  unfold shiftedSecond at hnext
  grind

/-- Exact example when the polynomial part has degree two: the linear x
    terms of both inner maps must also be included in the next coefficient. -/
theorem quadratic_pair_coeffs (a b c u v x : Rat) :
    u*(x-(a*(x-1)*(x-1)+b*(x-1)+c)) -
    v*(x-(a*(x-2)*(x-2)+b*(x-2)+c)) =
    (v-u)*a*x*x +
    (u*(1-b+2*a)-v*(1-b+4*a))*x +
    u*(-a+b-c)-v*(-4*a+2*b-c) := by
  grind

theorem quadratic_pair_linear_ne {a b u v : Rat} (ha : a ≠ 0) (hu : u ≠ 0)
    (hquadratic : (v-u)*a = 0) :
    u*(1-b+2*a)-v*(1-b+4*a) ≠ 0 := by
  grind

/-- In a minimal-relation derivative, if one shortest term is constant,
    vanishing of the two-term residual forces a matched nonzero term. -/
theorem nonzero_group_weight {a b ex ey : Rat} (ha : a ≠ 0) (hex : ex ≠ 0)
    (h : a*ex+b*ey = 0) : b ≠ 0 ∧ ey ≠ 0 := by
  grind

theorem pair_exponential_ratio {a b ex ey : Rat}
    (hey : ey ≠ 0) (h : a*ex+b*ey = 0) :
    a*(ex/ey) = -b := by
  have h' : a*ex = -b*ey := by grind
  calc
    a*(ex/ey) = (a*ex)/ey := by rw [Rat.div_def ex ey, Rat.div_def (a*ex) ey, Rat.mul_assoc]
    _ = (-b*ey)/ey := congrArg (fun y : Rat => y/ey) h'
    _ = -b := Rat.mul_div_cancel hey

/-- An exposed ray increasing in both shifts distinguishes different
    outer degrees: the leading real-log coefficient is degree times C. -/
theorem outer_degrees_separated {d e c : Rat} (hc : 0 < c) (h : d < e) :
    d*c < e*c := Rat.mul_lt_mul_of_pos_right h hc

#print axioms affine_survivor
#print axioms affine_coefficients_zero
#print axioms leading_scalar_eq
#print axioms entire_shift_lock
#print axioms shifted_second_gap
#print axioms shifted_second_ne
#print axioms nonlinear_pair_contradiction
#print axioms quadratic_pair_coeffs
#print axioms quadratic_pair_linear_ne
#print axioms nonzero_group_weight
#print axioms pair_exponential_ratio
#print axioms outer_degrees_separated

end QExponential
