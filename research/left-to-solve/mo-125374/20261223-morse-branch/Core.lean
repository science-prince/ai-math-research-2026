import Lean

set_option autoImplicit false
namespace StationarySpline
def sq (a : Rat) : Rat := a*a
def prim (t s : Rat) : Rat := t*s-s*s/2

theorem centered_full_cell (t c h : Rat) :
    prim t (c+h/2) - prim t (c-h/2) = h*(t-c) := by
  unfold prim
  grind

theorem centered_left_half (t h : Rat) :
    prim t t - prim t (t-h/2) = h*h/8 := by
  unfold prim
  grind

theorem centered_total_moment (t a v x h : Rat) :
    x+t*v+(prim t t-prim t (t-h/2))*a - h*h*a/8 = x+t*v := by
  rw [centered_left_half]
  grind

theorem nodal_two_step (x v a h : Rat) :
    (x+h*v+h*(v+h*a))-2*(x+h*v)+x = h*h*a := by grind

theorem triangular_adjoint_term (h i j v w : Rat) :
    w*(h*(j-i)*v) = (h*(j-i)*w)*v := by grind

theorem polynomial_residual (a da x dx c d e t : Rat) :
    a+t*da-(c+d*(x+t*dx)+e*(x+t*dx)^2) =
    (a-(c+d*x+e*x^2))+t*(da-(d+2*e*x)*dx)-t*t*e*dx*dx := by
  grind

theorem energy_pair_coeff (r p q v s t : Rat) :
    sq (r+s*p+t*q+s*t*v)-sq (r+s*p)-sq (r+t*q)+sq r =
    2*s*t*(p*q+r*v)+ s*t*(2*s*p*v+2*t*q*v+s*t*v*v) := by
  unfold sq
  grind

theorem relative_energy_coefficient (a v : Rat) :
    (a-v)*a-sq (a-v)/2=(sq a-sq v)/2 := by
  unfold sq
  grind

theorem projection_defect (g a p : Rat) :
    sq (g-a)+sq p-2*p*(g-a)=sq (g-a-p) := by
  unfold sq
  grind

abbrev QS := Rat × Rat
def addQ (a b : QS) : QS := (a.1+b.1,a.2+b.2)
def mulQ (a b : QS) : QS := (a.1*b.1+3*a.2*b.2,a.1*b.2+a.2*b.1)
def negQ (a : QS) : QS := (-a.1,-a.2)
def root : QS := (-2,1)
def b0 : QS := (0,2)
def b1 : QS := mulQ root b0
def b2 : QS := mulQ root b1

theorem halfline_root : addQ (addQ (mulQ root root) (mulQ (4,0) root)) (1,0) = (0,0) := by decide +kernel
theorem halfline_left_row : addQ (mulQ (2,0) b0) b1 = (6,0) := by decide +kernel
theorem halfline_next_row : addQ (addQ b0 (mulQ (4,0) b1)) b2 = (0,0) := by decide +kernel
theorem halfline_profile_amplitude : mulQ ((-1:Rat)/2,0) b0 = (0,-1) := by decide +kernel
theorem leading_norm_constant : mulQ (1/4,0) b0 = (0,1/2) := by decide +kernel

theorem extended_form_decompose (xx yy xy : Rat) :
    (xx+yy+2*xy) - xx - yy = 2*xy := by grind

#print axioms centered_full_cell
#print axioms centered_left_half
#print axioms centered_total_moment
#print axioms nodal_two_step
#print axioms triangular_adjoint_term
#print axioms polynomial_residual
#print axioms energy_pair_coeff
#print axioms relative_energy_coefficient
#print axioms projection_defect
#print axioms halfline_root
#print axioms halfline_left_row
#print axioms halfline_next_row
#print axioms halfline_profile_amplitude
#print axioms leading_norm_constant
#print axioms extended_form_decompose
end StationarySpline
