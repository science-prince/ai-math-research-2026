import Lean

/-! Rational algebra and finite coefficient audits for PROOF.md.
The analytic integral representation, asymptotics, and Gaussian-style
moment envelope for the actual continuous measure are paper arguments. -/

set_option autoImplicit false

namespace MAGMMoments

def sq (x : Rat) : Rat := x*x
def den (z s : Rat) : Rat := 1-z*s

-- Real/imaginary algebra of w/(1-t*w^2), before dividing by |1-t*w^2|^2.
theorem pick_imaginary_numerator (x y t : Rat) :
    y*(1-t*(sq x-sq y)) + x*(2*t*x*y)
      = (1+t*(sq x+sq y))*y := by
  unfold sq
  grind

theorem circular_denominator (x y t : Rat) (h : sq x+sq y=1) :
    sq (1-t*(sq x-sq y)) + sq (2*t*x*y)
      = sq (1-t)+4*t*sq y := by
  have h2 := congrArg sq h
  have hm := congrArg (fun w : Rat => sq t*w) h2
  unfold sq at *
  grind

-- Cleared identity for the positive Jensen error of s ↦ (1-zs)^(-1).
theorem convex_remainder (z s b : Rat) :
    sq (den z b) - den z s*den z b - z*(s-b)*den z s
      = sq z*sq (s-b) := by
  unfold den sq
  grind

-- Cleared identity for the negative Jensen error of s ↦ (1-s)/(1-zs).
theorem concave_remainder (z s c : Rat) :
    (1-c)*den z c*den z s - (1-z)*(s-c)*den z s -
      (1-s)*sq (den z c) = z*(1-z)*sq (s-c) := by
  unfold den sq
  grind

theorem moment_hankel_expansion (s t : Rat) :
    sq (s-t) = sq s + sq t - 2*s*t := by
  unfold sq
  grind

theorem gauss_radau_left_moments (m0 m1 m2 c w0 w : Rat)
    (h0 : w0+w=m0) (h1 : w*c=m1) (hc : m1*c=m2) :
    w0+w=m0 ∧ w*c=m1 ∧ w*sq c=m2 := by
  have h2 := congrArg (fun a : Rat => a*c) h1
  unfold sq
  grind

theorem gauss_radau_right_moments (m0 m1 m2 b w w1 : Rat)
    (h0 : w+w1=m0) (h1 : w*(1-b)=m0-m1)
    (hb : (m0-m1)*b=m1-m2) :
    w+w1=m0 ∧ w*b+w1=m1 ∧ w*sq b+w1=m2 := by
  have h2 := congrArg (fun a : Rat => a*b) h1
  unfold sq
  grind

theorem envelope_parameters (m0 m1 m2 c b : Rat)
    (hc : m1*c=m2) (hb : (m0-m1)*b=m1-m2) :
    m1*(m0-m1)*(c-b)=m0*m2-sq m1 := by
  have h1 := congrArg (fun a : Rat => a*(m0-m1)) hc
  have h2 := congrArg (fun a : Rat => m1*a) hb
  unfold sq
  grind

theorem envelope_numerator (z a d b c : Rat) (h : a*b=d) :
    (a*den z c + z*d)*den z b - a*den z c
      = sq z*d*(c-b) := by
  have h2 := congrArg (fun t : Rat => z*t*den z c) h
  unfold den sq at *
  grind

theorem denominator_pos (z s : Rat) (hz : 0 ≤ z) (hz' : z < 1)
    (hs' : s ≤ 1) : 0 < den z s := by
  have hm := Rat.mul_le_mul_of_nonneg_left hs' hz
  unfold den
  grind

-- Coefficients of 2F1(1/2,1/2;1;z), with K(0) divided out.
def hcoef : Nat → Rat
  | 0 => 1
  | n+1 => hcoef n*sq ((2*(n : Rat)+1)/(2*(n : Rat)+2))

def ecoef (n : Nat) : Rat := hcoef n/(1-2*(n : Rat))

def vlist : Nat → List Rat
  | 0 => []
  | n+1 =>
    let vs := vlist n
    let ks := (List.range n).map (fun i => hcoef (n-i)*vs[i]?.getD 0)
    vs ++ [(hcoef (n+1)-ecoef (n+1))/2 - ks.foldl (·+·) 0]

theorem coefficient_audit :
    vlist 6 = [1/4, 1/32, 1/64, 41/4096, 59/8192, 727/131072] := by
  decide +kernel

theorem first_envelope_nodes :
    ((1/4 : Rat)-(7/32))/(1/2-1/4)=1/8 ∧ (7/32 : Rat)/(1/4)=7/8 := by
  decide +kernel

#print axioms pick_imaginary_numerator
#print axioms circular_denominator
#print axioms convex_remainder
#print axioms concave_remainder
#print axioms moment_hankel_expansion
#print axioms gauss_radau_left_moments
#print axioms gauss_radau_right_moments
#print axioms envelope_parameters
#print axioms envelope_numerator
#print axioms denominator_pos
#print axioms coefficient_audit
#print axioms first_envelope_nodes
end MAGMMoments
