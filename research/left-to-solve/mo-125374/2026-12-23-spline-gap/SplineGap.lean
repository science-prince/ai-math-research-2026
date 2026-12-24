import Lean

set_option autoImplicit false
namespace SplineGap
def mass (p q : Rat) : Rat := (p*p+p*q+q*q)/3
def edge (p q : Rat) : Rat := (q-p)*(q-p)
def lump (p q : Rat) : Rat := (p*p+q*q)/2

theorem cell_defect (p q : Rat) : lump p q - mass p q = edge p q / 6 := by
  unfold lump mass edge
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg hn hn
    grind

theorem cell_lower (p q : Rat) : lump p q / 3 ≤ mass p q := by
  unfold lump mass
  have hs : 0 ≤ (p+q)*(p+q) := sq_nonneg (p+q)
  grind

theorem edge_nonneg (p q : Rat) : 0 ≤ edge p q := sq_nonneg (q-p)

theorem cell_upper (p q : Rat) : mass p q ≤ lump p q := by
  have h := cell_defect p q
  have he := edge_nonneg p q
  grind

def integrateLinearSquare (p q : Rat) : Rat :=
  p*p + p*(q-p) + (q-p)*(q-p)/3

theorem integrate_linear_square (p q : Rat) :
    integrateLinearSquare p q = mass p q := by
  unfold integrateLinearSquare mass
  grind

theorem moment_left_via_coefficients (p q : Rat) :
    p + (q-2*p)/2 - (q-p)/3 = (2*p+q)/6 := by grind

theorem moment_right_via_coefficients (p q : Rat) :
    p/2 + (q-p)/3 = (p+2*q)/6 := by grind

theorem cubic_step (x v p q h : Rat) :
    x+h*v+h*h*(2*p+q)/6 =
    x+h*v + h*h*p/2 + h*h*(q-p)/6 := by grind

theorem velocity_step (v p q h : Rat) :
    v+h*(p+q)/2 = v+h*p + h*(q-p)/2 := by grind

theorem central_nodal_identity (x v p q r h : Rat) :
    (x+h*v+h*h*(2*p+q)/6) + h*(v+h*(p+q)/2) +
      h*h*(2*q+r)/6 - 2*(x+h*v+h*h*(2*p+q)/6) + x =
      h*h*(p+4*q+r)/6 := by grind

def sweep (f : Rat → Rat → Rat) (p : Rat) : List Rat → Rat
  | [] => 0
  | q :: qs => f p q + sweep f q qs

theorem sweep_defect (p : Rat) (xs : List Rat) :
    sweep lump p xs - sweep mass p xs = sweep edge p xs / 6 := by
  induction xs generalizing p with
  | nil => simp [sweep]; decide +kernel
  | cons q qs ih =>
    simp only [sweep]
    have hi := ih q
    have hc := cell_defect p q
    grind

theorem sweep_lower (p : Rat) (xs : List Rat) :
    sweep lump p xs / 3 ≤ sweep mass p xs := by
  induction xs generalizing p with
  | nil => simp [sweep]; decide +kernel
  | cons q qs ih =>
    simp only [sweep]
    have hi := ih q
    have hc := cell_lower p q
    grind

theorem sweep_upper (p : Rat) (xs : List Rat) :
    sweep mass p xs ≤ sweep lump p xs := by
  induction xs generalizing p with
  | nil => simp [sweep]
  | cons q qs ih =>
    simp only [sweep]
    have hi := ih q
    have hc := cell_upper p q
    grind

def sqSum : List Rat → Rat
  | [] => 0
  | q :: qs => q*q + sqSum qs

def lastR (p : Rat) : List Rat → Rat
  | [] => p
  | q :: qs => lastR q qs

theorem sweep_lump_exact (p : Rat) (xs : List Rat) :
    sweep lump p xs =
      p*p + sqSum xs - (p*p + lastR p xs * lastR p xs)/2 := by
  induction xs generalizing p with
  | nil => simp [sweep, sqSum, lastR]; grind
  | cons q qs ih =>
    simp only [sweep, lump, lastR, sqSum]
    have hi := ih q
    grind

theorem sweep_mass_coercivity (p q : Rat) (xs : List Rat) :
    (p*p + q*q + sqSum xs)/6 ≤ sweep mass p (q :: xs) := by
  induction xs generalizing p q with
  | nil =>
    simp only [sqSum, sweep]
    have h := cell_lower p q
    unfold lump at h
    grind
  | cons r rs ih =>
    simp only [sqSum, sweep]
    have hi := ih q r
    simp only [sweep] at hi
    have hl := cell_lower p q
    have hq := sq_nonneg q
    unfold lump at hl
    grind

theorem endpoint_support_identity (x p q r : Rat) :
    q - (p+4*q+r)/6 - (2*q-p-r)/6 = 0 ∧
    x - (2*x+q)/6 = (4*x-q)/6 := by grind

theorem inverse_defect_identity (aa qa heat : Rat) :
    (qa + heat - 2*aa) + (aa-qa) = heat - aa := by grind

theorem affine_energy (p q t : Rat) :
    (p + t*(q-p))*(p + t*(q-p)) +
      (q - t*(q-p))*(q - t*(q-p)) -
      (p+q)*(p+q)/2 = (2*t-1)*(2*t-1)*(q-p)*(q-p)/2 := by grind

theorem high_winding_sum_identity (d1 d2 d3 k m : Rat)
    (h1 : d1 = k/(m-1)) (h2 : d2 = -2*k/m) (h3 : d3 = k/(m-1))
    (hm1 : m-1 ≠ 0) (hm0 : m ≠ 0) :
    (m-1)*d1*d1 + m*d2*d2 + (m-1)*d3*d3 =
      2*k*k/(m-1) + 4*k*k/m := by grind

-- Q(sqrt(3)) elements are encoded faithfully by their two coefficients.
abbrev Qsqrt3 := Rat × Rat
def qadd (a b : Qsqrt3) : Qsqrt3 := (a.1+b.1,a.2+b.2)
def qmul (a b : Qsqrt3) : Qsqrt3 := (a.1*b.1+3*a.2*b.2,a.1*b.2+a.2*b.1)
def rootTerm : Qsqrt3 := (-2,1)
def x0 : Qsqrt3 := (6,-6)
def x1 : Qsqrt3 := (-18,12)
def x2 : Qsqrt3 := qmul rootTerm x1
theorem decay_root : qadd (qadd (qmul rootTerm rootTerm) (qmul (4,0) rootTerm)) (1,0) = (0,0) := by decide +kernel
theorem left_row_exact : qadd (qmul (2,0) x0) x1 = (-6,0) := by decide +kernel
theorem second_row_exact :
    qadd (qadd x0 (qmul (4,0) x1)) x2 = (6,0) := by decide +kernel
theorem boundary_constant : qadd ((1:Rat)/6,0)
    (qmul (qadd x1 (qmul (-1,0) x0)) ((1:Rat)/36,0)) =
    (-(1:Rat)/2,(1:Rat)/2) := by decide +kernel

#print axioms sq_nonneg
#print axioms cell_defect
#print axioms cell_lower
#print axioms cell_upper
#print axioms sweep_defect
#print axioms sweep_lower
#print axioms sweep_upper
#print axioms sweep_lump_exact
#print axioms sweep_mass_coercivity
#print axioms integrate_linear_square
#print axioms moment_left_via_coefficients
#print axioms moment_right_via_coefficients
#print axioms cubic_step
#print axioms velocity_step
#print axioms central_nodal_identity
#print axioms endpoint_support_identity
#print axioms inverse_defect_identity
#print axioms affine_energy
#print axioms high_winding_sum_identity
#print axioms decay_root
#print axioms left_row_exact
#print axioms second_row_exact
#print axioms boundary_constant
end SplineGap
