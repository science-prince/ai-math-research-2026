import Lean

/-! Finite rational certificate accompanying the real-variable proof in PROOF.md.
The square-root and infinite-limit arguments, including optimality, are paper scope. -/

set_option autoImplicit false
namespace MAGMTail
def stepA (a b s : Rat) : Rat := (a+b)/2+s
def stepB (s : Rat) : Rat := 2*s
def sq (x : Rat) : Rat := x*x

theorem shifted_step (xi eta z s : Rat) :
    (xi+eta)/2-(z-s) = stepA (xi-z) (eta-z) s ∧
    (z+s)-(z-s) = stepB s := by
  unfold stepA stepB
  grind

theorem energy_step (x y : Rat) :
    stepA (sq x) (sq y) (x*y) = 2*sq ((x+y)/2) ∧
    stepB (x*y) = 2*(x*y) := by
  unfold stepA stepB sq
  grind

theorem gap_step (x y : Rat) :
    stepA (sq x) (sq y) (x*y) - stepB (x*y) = sq (x-y)/2 := by
  unfold stepA stepB sq
  grind

theorem gap_factor (x y : Rat) :
    2*(stepA (sq x) (sq y) (x*y)-stepB (x*y))*(x+y) =
      (sq x-sq y)*(x-y) := by
  rw [gap_step]
  unfold sq
  grind

theorem gap_ratio_stable (x y : Rat) :
    2*(stepA (sq x) (sq y) (x*y)-stepB (x*y))*sq (x+y) =
      sq (sq x-sq y) := by
  rw [gap_step]
  unfold sq
  grind

theorem signed_escape_formula (u v : Rat) :
    stepA (-sq u) (-sq v) (u*v) = -sq (u-v)/2 ∧
    stepB (u*v) = 2*u*v := by
  unfold stepA stepB sq
  grind

theorem negative_diagonal (u : Rat) :
    stepA (-sq u) (-sq u) (sq u) = 0 ∧
    stepB (sq u) = 2*sq u := by
  unfold stepA stepB sq
  grind

theorem axes_step (a b : Rat) :
    stepA a 0 0 = a/2 ∧ stepA 0 b 0 = b/2 ∧ stepB 0 = 0 := by
  unfold stepA stepB
  grind

theorem ratio_cross (r s p : Rat) (hs : sq s + sq r = 1)
    (hp : (1+s)*p = 1-s) : p*sq (1+s) = sq r := by
  have hm := congrArg (fun w : Rat => (1+s)*w) hp
  unfold sq at *
  grind

theorem catalan_equation (r s p : Rat) (hs : sq s + sq r = 1)
    (hp : (1+s)*p = 1-s) : 4*p = sq r * sq (1+p) := by
  have h := ratio_cross r s p hs hp
  have he : (1+s)*(1+p) = 2 := by grind
  have he2 := congrArg sq he
  have hm := congrArg (fun w : Rat => p*w) he2
  have hq := congrArg (fun w : Rat => w*sq (1+p)) h
  unfold sq at *
  grind

theorem sq_pos (t : Rat) (ht : t ≠ 0) : 0 < sq t := by
  by_cases h : 0 < t
  · exact Rat.mul_pos h h
  · have hn : 0 < -t := by grind
    have hm := Rat.mul_pos hn hn
    unfold sq
    grind

theorem signed_escape_strict (u v : Rat) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    stepA (-sq u) (-sq v) (u*v) * stepB (u*v) < 0 := by
  have hsq := sq_pos (u-v) (by grind)
  have hab := signed_escape_formula u v
  have hA : 0 < -(stepA (-sq u) (-sq v) (u*v)) := by grind
  have hB : 0 < stepB (u*v) := by
    have hm := Rat.mul_pos hu hv
    grind
  have hprod := Rat.mul_pos hA hB
  grind

theorem ratio_contraction (r s p : Rat) (hs : sq s + sq r = 1)
    (hp : (1+s)*p = 1-s) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 0 ≤ p) :
    sq r/4 ≤ p ∧ p ≤ sq r := by
  have hlo : 1 ≤ sq (1+s) := by
    have hh := Rat.mul_nonneg hs0 hs0
    unfold sq
    grind
  have hhi : sq (1+s) ≤ 4 := by
    have hh := Rat.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ 3+s by grind)
    unfold sq
    grind
  have hl := Rat.mul_le_mul_of_nonneg_left hlo hp0
  have hh := Rat.mul_le_mul_of_nonneg_left hhi hp0
  have hr := ratio_cross r s p hs hp
  grind

theorem gap_contraction (d e r : Rat) (hd : 0 ≤ d) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : 2*e = d*r) : 0 ≤ e ∧ e ≤ d/2 := by
  have h0 := Rat.mul_nonneg hd hr0
  have h1 := Rat.mul_le_mul_of_nonneg_left hr1 hd
  grind

def firstTerm (r t : Rat) : Rat := 1/2 + (r/2)*t

theorem two_steps (r p t : Rat) :
    firstTerm r (firstTerm p t) = 1/2+r/4+(r*p/4)*t := by
  unfold firstTerm
  grind

theorem three_steps (r p q t : Rat) :
    firstTerm r (firstTerm p (firstTerm q t)) =
      1/2+r/4+r*p/8+(r*p*q/8)*t := by
  unfold firstTerm
  grind

def horner (r : Rat) : List Rat → Rat
  | [] => 0
  | c::cs => c+r*horner r cs

theorem horner_pos_bounded (r : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (cs : List Rat)
    (hcs : ∀ c ∈ cs, 0 ≤ c) :
    0 ≤ horner r cs ∧ horner r cs ≤ horner 1 cs := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have hi := ih (fun b hb => hcs b (by simp [hb]))
    have h0 := Rat.mul_nonneg hr0 hi.1
    have h1 := Rat.mul_le_mul_of_nonneg_right hr1 hi.1
    simp only [horner]
    grind

def p3 (r : Rat) : Rat := 1/2 + r/4 + r^3/32 + r^5/64 + 41*r^7/4096
def a9 : Rat := 59/8192
def tailMax : Rat := 791/4096

theorem endpoint_constants :
    p3 1 + tailMax = 1 ∧ tailMax-a9 = 1523/8192 ∧ 0 < a9 := by
  decide +kernel

theorem finite_poly_enclosure (r : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (cs : List Rat) (hcs : ∀ c ∈ cs, 0 ≤ c) (hm : horner 1 cs ≤ tailMax-a9) :
    p3 r+a9*r^9 ≤ p3 r+r^9*(a9+horner r cs) ∧
    p3 r+r^9*(a9+horner r cs) ≤ p3 r+tailMax*r^9 := by
  have hb := horner_pos_bounded r hr0 hr1 cs hcs
  have hr : 0 ≤ r^9 := Rat.pow_nonneg hr0
  have hlo := Rat.mul_nonneg hr hb.1
  have hhi := Rat.mul_le_mul_of_nonneg_left (show a9+horner r cs ≤ tailMax by grind) hr
  grind

theorem realignment (xi d r : Rat) :
    (xi-d*(p3 r+a9*r^9))-(xi-d*(p3 r+tailMax*r^9))
      = (1523/8192)*d*r^9 := by
  unfold a9 tailMax
  grind

-- Finite coefficient ring with all exponents >= 10 discarded.
def trunc (f : Nat → Rat) : List Rat := (List.range 10).map f
def coeff (u : List Rat) (n : Nat) : Rat := u[n]?.getD 0
def padd (u v : List Rat) : List Rat := trunc (fun i => coeff u i+coeff v i)
def pscale (a : Rat) (u : List Rat) : List Rat := trunc (fun i => a*coeff u i)
def pmul (u v : List Rat) : List Rat := trunc (fun n =>
    ((List.range (n+1)).map (fun i => coeff u i * coeff v (n-i))).foldl (· + ·) 0)
def pcompose (u v : List Rat) : List Rat :=
    u.foldr (fun a tail => padd [a] (pmul v tail)) []
def φTransform (u : List Rat) : List Rat :=
    pscale (1/4) (pmul [0,0,1] (pmul (padd [1] u) (padd [1] u)))
def φPoly : List Rat := (List.range 4).foldl (fun u _ => φTransform u) []
def uTransform (φ u : List Rat) : List Rat :=
    padd [1/2] (pscale (1/2) (pmul [0,1] (pcompose u φ)))
def uPoly : List Rat := (List.range 4).foldl (fun u _ => uTransform φPoly u) []

theorem phi_coefficients : φPoly = [0,0,1/4,0,1/8,0,5/64,0,7/128,0] := by
  decide +kernel

theorem phi_fixed_mod10 : φTransform φPoly = φPoly := by
  decide +kernel

theorem u_coefficients : uPoly = [1/2,1/4,0,1/32,0,1/64,0,41/4096,0,59/8192] := by
  decide +kernel

theorem u_fixed_mod10 : uTransform φPoly uPoly = uPoly := by
  decide +kernel

#print axioms shifted_step
#print axioms energy_step
#print axioms gap_step
#print axioms gap_factor
#print axioms gap_ratio_stable
#print axioms signed_escape_formula
#print axioms negative_diagonal
#print axioms axes_step
#print axioms ratio_cross
#print axioms catalan_equation
#print axioms sq_pos
#print axioms signed_escape_strict
#print axioms ratio_contraction
#print axioms gap_contraction
#print axioms two_steps
#print axioms three_steps
#print axioms horner_pos_bounded
#print axioms endpoint_constants
#print axioms finite_poly_enclosure
#print axioms realignment
#print axioms phi_coefficients
#print axioms phi_fixed_mod10
#print axioms u_coefficients
#print axioms u_fixed_mod10
end MAGMTail
