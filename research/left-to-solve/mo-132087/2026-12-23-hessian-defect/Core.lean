import Lean

namespace HessianCone

def sq (x : Rat) : Rat := x*x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  unfold sq
  rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by simpa using Rat.neg_le_neg h
    have hh := Rat.mul_nonneg h' h'
    have he : (-x)*(-x) = x*x := by grind
    simpa [he] using hh

def CL (x y z w : Rat) : Rat :=
  sq x*sq y + sq y*sq z + sq z*sq x + sq (sq w) - 4*x*y*z*w

theorem CL_pos_split (x y z w : Rat) :
    CL x y z w = sq y*sq (x-z) + sq (x*z-sq w) + (2*(x*z))*sq (y-w) := by
  unfold CL sq
  grind

theorem CL_neg_split (x y z w : Rat) :
    CL x y z w = sq y*sq (x+z) + sq (x*z+sq w) + (2*(-(x*z)))*sq (y+w) := by
  unfold CL sq
  grind

theorem CL_nonneg (x y z w : Rat) : 0 ≤ CL x y z w := by
  have hh : (0 : Rat) ≤ 2 := by decide
  rcases (Rat.le_total : (0 : Rat) ≤ x*z ∨ x*z ≤ 0) with h | h
  · rw [CL_pos_split]
    exact Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (sq_nonneg y) (sq_nonneg (x-z))) (sq_nonneg (x*z-sq w)))
      (Rat.mul_nonneg (Rat.mul_nonneg hh h) (sq_nonneg (y-w)))
  · rw [CL_neg_split]
    have h' : 0 ≤ -(x*z) := by simpa using Rat.neg_le_neg h
    exact Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (sq_nonneg y) (sq_nonneg (x+z))) (sq_nonneg (x*z+sq w)))
      (Rat.mul_nonneg (Rat.mul_nonneg hh h') (sq_nonneg (y+w)))

structure Quad where
  x : Rat
  y : Rat
  z : Rat
  w : Rat
  xy : Rat
  yz : Rat
  zx : Rat
  zw : Rat
  xw : Rat
  yw : Rat

def s3 (v : Quad) := v.x+v.y+v.z

def pair3 (v : Quad) := sq (v.xy+v.zw) + sq (v.yz+v.xw) + sq (v.zx+v.yw)

def d3 (v : Quad) := sq (v.x-v.y) + sq (v.y-v.z) + sq (v.z-v.x)

def dNorm (v : Quad) := sq v.x + sq v.y + sq v.z + sq v.w

def oNorm (v : Quad) := sq v.xy + sq v.yz + sq v.zx + sq v.zw + sq v.xw + sq v.yw

/-- Fully symmetric quartic moments with the last variable distinguished.
A for x^4,y^4,z^4, B for x^2y^2,y^2z^2,z^2x^2,
C for x^2w^2,y^2w^2,z^2w^2, D for w^4, E for xyzw. Other moments vanish. -/
def form (A B C D E : Rat) (v : Quad) : Rat :=
  A*(sq v.x+sq v.y+sq v.z) + (2*B)*(v.x*v.y+v.y*v.z+v.z*v.x)
  + (2*C)*s3 v*v.w + D*sq v.w
  + B*(sq v.xy+sq v.yz+sq v.zx) + C*(sq v.zw+sq v.xw+sq v.yw)
  + (2*E)*(v.xy*v.zw+v.yz*v.xw+v.zx*v.yw)

theorem base_sos (v : Quad) :
    form 8 2 2 1 2 v = 2*d3 v + sq (2*s3 v+v.w) + 2*pair3 v := by
  unfold form d3 s3 pair3 sq
  grind

theorem isotropic_sos (v : Quad) :
    form 3 1 1 3 0 v = sq (s3 v+v.w) + 2*dNorm v + oNorm v := by
  unfold form dNorm oNorm s3 sq
  grind

theorem form_mix (v : Quad) :
    form 99 25 25 15 24 v = 12*form 8 2 2 1 2 v + form 3 1 1 3 0 v := by
  unfold form
  grind

theorem pair_nonneg (v : Quad) : 0 ≤ pair3 v :=
  Rat.add_nonneg (Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem d3_nonneg (v : Quad) : 0 ≤ d3 v :=
  Rat.add_nonneg (Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem diag_nonneg (v : Quad) : 0 ≤ dNorm v :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

theorem offdiag_nonneg (v : Quad) : 0 ≤ oNorm v :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

theorem base_nonneg (v : Quad) : 0 ≤ form 8 2 2 1 2 v := by
  rw [base_sos]
  have h : (0 : Rat) ≤ 2 := by decide
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg h (d3_nonneg v)) (sq_nonneg _))
    (Rat.mul_nonneg h (pair_nonneg v))

theorem mixed_at_least_norm (v : Quad) :
    dNorm v + oNorm v ≤ form 99 25 25 15 24 v := by
  rw [form_mix, isotropic_sos]
  have h : 0 ≤ 12 * form 8 2 2 1 2 v := Rat.mul_nonneg (by decide) (base_nonneg v)
  have hd := diag_nonneg v
  have hs := sq_nonneg (s3 v+v.w)
  grind

/-- Evaluation of the Choi–Lam quartic and Frobenius trace contraction. -/
def evalCL (B D E : Rat) := 3*B+D-4*E
def traceM (A B C D : Rat) := 3*A+D+6*B+6*C

theorem base_trace : traceM 8 2 2 1 = 49 := by simp only [traceM]; grind
theorem base_separation : evalCL 2 1 2 = -1 := by simp only [evalCL]; grind
theorem mix_trace : traceM 99 25 25 15 = 612 := by simp only [traceM]; grind
theorem mix_separation : evalCL 25 15 24 = -6 := by simp only [evalCL]; grind
theorem normalized_separation :
    evalCL (25/612) (15/612) (24/612) = -1/102 := by simp only [evalCL]; grind
theorem normalized_trace :
    traceM (99/612) (25/612) (25/612) (15/612) = 1 := by simp only [traceM]; grind

/-- Upper envelope for the separating functional when every selected moment
moves by at most the same amount. Three planar mixed moments are separate. -/
theorem perturbation_bound (b1 b2 b3 d e delta : Rat)
    (h1 : b1 ≤ 25/612 + delta) (h2 : b2 ≤ 25/612 + delta)
    (h3 : b3 ≤ 25/612 + delta) (h4 : d ≤ 15/612 + delta)
    (h5 : 24/612 - delta ≤ e)
    (hcone : 0 ≤ b1+b2+b3+d-4*e) :
    1/816 ≤ delta := by
  grind

#print axioms sq_nonneg
#print axioms CL_pos_split
#print axioms CL_neg_split
#print axioms CL_nonneg
#print axioms base_sos
#print axioms isotropic_sos
#print axioms form_mix
#print axioms pair_nonneg
#print axioms d3_nonneg
#print axioms diag_nonneg
#print axioms offdiag_nonneg
#print axioms base_nonneg
#print axioms mixed_at_least_norm
#print axioms base_trace
#print axioms base_separation
#print axioms mix_trace
#print axioms mix_separation
#print axioms normalized_separation
#print axioms normalized_trace
#print axioms perturbation_bound
end HessianCone
