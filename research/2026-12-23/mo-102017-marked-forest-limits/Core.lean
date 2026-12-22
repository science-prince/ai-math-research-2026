import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MarkedForest

def det2 (a b c d : Rat) : Rat := a*d-b*c

def d2 (a b u v : Rat) : Rat := a*v+b*u+u*v

theorem two_den (a b u v : Rat) :
    det2 (a+u) (-b) (-a) (b+v) = d2 a b u v := by
  unfold det2 d2
  grind

theorem two_path_den (a b u v : Rat) :
    u*(b+v)+a*v = d2 a b u v ∧ b*u+v*(a+u) = d2 a b u v := by
  unfold d2
  grind

theorem two_harmonic (a b u v k : Rat) :
    k*(b+v)*(a+u) - k*b*a = k*d2 a b u v ∧
    k*b*(b+v) - k*(b+v)*b = 0 := by
  unfold d2
  grind

theorem det2_mark (a b c d w s : Rat) :
    det2 a (b-s*w) c d = det2 a b c d + s*w*c := by
  unfold det2
  grind

def det3 (a b c d e f g h i : Rat) : Rat :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def d3 (a b c d e f u v w : Rat) : Rat :=
  u*v*w + u*v*(e+f) + u*w*(c+d) + v*w*(a+b) +
  u*(c*e+c*f+d*e) + v*(a*e+a*f+b*f) + w*(a*d+b*c+b*d)

theorem three_den (a b c d e f u v w : Rat) :
    det3 (a+b+u) (-c) (-e) (-a) (c+d+v) (-f) (-b) (-d) (e+f+w) =
    d3 a b c d e f u v w := by
  unfold det3 d3
  grind

theorem three_cycle_zero (a b c : Rat) :
    det3 a 0 (-c) (-a) b 0 0 (-b) c = 0 := by
  unfold det3
  grind

theorem three_path_mass (a b c d e f u v w : Rat) :
    u*((c+d+v)*(e+f+w)-d*f) +
    v*(a*(e+f+w)+b*f) +
    w*(b*(c+d+v)+a*d) = d3 a b c d e f u v w := by
  unfold d3
  grind

theorem three_mark0 (a b c d e f u v w k s : Rat) :
    det3 (a+b+u-s*k) (-c) (-e) (-a) (c+d+v) (-f) (-b) (-d) (e+f+w)
    = d3 a b c d e f u v w - s*k*((c+d+v)*(e+f+w)-d*f) := by
  unfold det3 d3
  grind

theorem three_mark1 (a b c d e f u v w k s : Rat) :
    det3 (a+b+u) (-c) (-e) (-a-s*k) (c+d+v) (-f) (-b) (-d) (e+f+w)
    = d3 a b c d e f u v w - s*k*(c*(e+f+w)+d*e) := by
  unfold det3 d3
  grind

theorem three_mark2 (a b c d e f u v w k s : Rat) :
    det3 (a+b+u) (-c) (-e) (-a) (c+d+v) (-f) (-b-s*k) (-d) (e+f+w)
    = d3 a b c d e f u v w - s*k*(e*(c+d+v)+f*c) := by
  unfold det3 d3
  grind

theorem split_mark (k d e : Rat) : (d+e)*k = d*k+e*k := by grind

theorem stochastic_augmented (r d δ : Rat) (h : r+d=1) :
    (1-δ)*r + d + δ*(1-d) = 1 := by grind

theorem columns_scale2 (a b c d x y : Rat) :
    det2 (x*a) (y*b) (x*c) (y*d) = x*y*det2 a b c d := by
  unfold det2
  grind

theorem columns_scale3 (a b c d e f g h i x y z : Rat) :
    det3 (x*a) (y*b) (z*c) (x*d) (y*e) (z*f) (x*g) (y*h) (z*i) =
    x*y*z*det3 a b c d e f g h i := by
  unfold det3
  grind

theorem log_oscillation_add (a b c d : Rat) :
    (b+d)-(a+c) = (b-a)+(d-c) := by grind

theorem likelihood_secant_gap (m M μ L : Rat) :
    (L-m)*(M-μ)-(L-μ)*(M-m) = (μ-m)*(M-L) := by grind

theorem likelihood_secant_high (m M μ L : Rat) (hm : m ≤ μ) (hM : L ≤ M) :
    (L-μ)*(M-m) ≤ (L-m)*(M-μ) := by
  have h1 : 0 ≤ μ-m := (Rat.le_iff_sub_nonneg m μ).mp hm
  have h2 : 0 ≤ M-L := (Rat.le_iff_sub_nonneg L M).mp hM
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [likelihood_secant_gap]
  exact Rat.mul_nonneg h1 h2

theorem likelihood_secant_low (m M μ L : Rat) (hm : m ≤ L) (hM : μ ≤ M) :
    0 ≤ (L-m)*(M-μ) := Rat.mul_nonneg
      ((Rat.le_iff_sub_nonneg m L).mp hm)
      ((Rat.le_iff_sub_nonneg μ M).mp hM)

theorem likelihood_optimum_gap (m r μ : Rat) :
    (r-1)*(m*r*r-m)*μ - (r+1)*(μ-m)*(m*r*r-μ) =
      (r+1)*(μ-m*r)*(μ-m*r) := by grind

theorem likelihood_optimum (m r μ : Rat) (hr : 0 ≤ r+1) :
    (r+1)*(μ-m)*(m*r*r-μ) ≤ (r-1)*(m*r*r-m)*μ := by
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [likelihood_optimum_gap, Rat.mul_assoc]
  apply Rat.mul_nonneg hr
  by_cases h : 0 ≤ μ-m*r
  · exact Rat.mul_nonneg h h
  · have hneg : μ-m*r ≤ 0 := by grind
    have hn : 0 ≤ -(μ-m*r) := by grind
    have hnn := Rat.mul_nonneg hn hn
    grind

theorem likelihood_witness (r : Rat) :
    r*(1+r)-(1+r) = (r-1)*(1+r) := by grind

theorem interior_gap (a b : Rat) :
    (a*a+a*b+b*b) - 3*(a*b) = (a-b)*(a-b) := by grind

theorem interior_bound (a b : Rat) : 3*(a*b) ≤ a*a+a*b+b*b := by
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [interior_gap]
  by_cases h : 0 ≤ a-b
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -(a-b) := by grind
    have hh := Rat.mul_nonneg hn hn
    grind

theorem interior_symmetry (a b : Rat) :
    a*a+a*b+b*b = b*b+b*a+a*a := by grind

theorem three_exponents (x y : Nat) :
    (2*x < x+y ∧ x+y < 2*y ↔ x<y) ∧
    (2*y < x+y ∧ x+y < 2*x ↔ y<x) ∧
    (2*x = x+y ↔ x=y) := by omega

theorem face_gap_offset (a b x y u v z w : Rat) :
    a*(x*u+z)+b*(y*v+w) = a*x*u+b*y*v+(a*z+b*w) := by grind

theorem cycle_mix_den (a b : Rat) :
    d2 (1-a*a-b*b) (1-a*b) (a*a+b*b) (a*b) =
      a*a+b*b+a*b-(a*a+b*b)*(a*b) := by
  unfold d2
  grind

#print axioms two_den
#print axioms two_path_den
#print axioms two_harmonic
#print axioms det2_mark
#print axioms three_den
#print axioms three_cycle_zero
#print axioms three_path_mass
#print axioms three_mark0
#print axioms three_mark1
#print axioms three_mark2
#print axioms split_mark
#print axioms stochastic_augmented
#print axioms columns_scale2
#print axioms columns_scale3
#print axioms log_oscillation_add
#print axioms likelihood_secant_gap
#print axioms likelihood_secant_high
#print axioms likelihood_secant_low
#print axioms likelihood_optimum_gap
#print axioms likelihood_optimum
#print axioms likelihood_witness
#print axioms interior_gap
#print axioms interior_bound
#print axioms interior_symmetry
#print axioms three_exponents
#print axioms face_gap_offset
#print axioms cycle_mix_den

end MarkedForest
