import Lean

/- Low-SNR rational core only: exact resolvent algebra, finite moment
   log-convexity, and coordinate-vertex algebra. No density, Laplace
   asymptotic, Borel integral, or multidimensional MMSE in this file. -/
namespace PilotLowSNR

def geom (q : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => geom q n + q ^ n

theorem geomCleared (q : Rat) (n : Nat) :
    (1-q)*geom q n = 1-q^n := by
  induction n with
  | zero => simp [geom]; grind
  | succ n ih =>
    rw [geom, Rat.pow_succ]
    grind

theorem resolventRemainderNumerator (s x : Rat) (n : Nat) :
    s - (1+s*x)*(s*geom (-(s*x)) n) = s*(-(s*x))^n := by
  have h := geomCleared (-(s*x)) n
  grind

theorem resolventRemainder (s x y : Rat) (n : Nat)
    (hy : (1+s*x)*y=1) :
    s*y-s*geom (-(s*x)) n = s*(-(s*x))^n*y := by
  have h := geomCleared (-(s*x)) n
  calc
    s*y - s*geom (-(s*x)) n =
        s*y - s*y*((1+s*x)*geom (-(s*x)) n) := by grind
    _ = s*(-(s*x))^n*y := by grind

theorem separateLaplaceKernel {s x y : Rat} (hy : (1+s*x)*y=1) :
    1-y = x*(s*y) := by grind

theorem shiftReciprocal {d z : Rat} (h : (1-d)*z=1) :
    z-1-d = d*d*z := by grind

theorem reciprocalDifference {u v p q : Rat} (hu : u*p=1) (hv : v*q=1) :
    p-q = (v-u)*p*q := by
  calc
    p-q = p*(v*q)-(u*p)*q := by rw [hv, hu]; grind
    _ = (v-u)*p*q := by grind

-- A 2×2 spectator block: exactly the polynomial Schur complement.
theorem schurThree (z d a b c f g : Rat) :
    (z-d)*(z-a)*(z-b) - (z-d)*c*c
        - f*f*(z-b) - 2*f*g*c - g*g*(z-a) =
    (z-d)*((z-a)*(z-b)-c*c)
        - (f*((z-b)*f+c*g)+g*(c*f+(z-a)*g)) := by grind

theorem traceGapTwo (p q rho : Rat) :
    (p+q)^2-(p*p+q*q+2*p*q*rho*rho) = 2*p*q*(1-rho*rho) := by grind

theorem traceGapThree (p q r a b c : Rat) :
    (p+q+r)^2-(p*p+q*q+r*r+2*(p*q*a*a+p*r*b*b+q*r*c*c)) =
      2*(p*q*(1-a*a)+p*r*(1-b*b)+q*r*(1-c*c)) := by grind

theorem vertexCouplings (q r a b : Rat) :
    (q+r)-(q*a*a+r*b*b) = q*(1-a*a)+r*(1-b*b) := by grind

theorem vertexSecondOrder (t h e : Rat) :
    (1-t)+(1-t)*h+e - (1-(t-h)) = e-t*h := by grind

theorem vertexErrorEnvelope {t h e : Rat}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hb : h ≤ t)
    (hel : -(4*t*t) ≤ e) (heu : e ≤ 4*t*t) :
    -(5*t*t) ≤ ((1-t)+(1-t)*h+e - (1-(t-h))) ∧
      ((1-t)+(1-t)*h+e - (1-(t-h))) ≤ 5*t*t := by
  rw [vertexSecondOrder]
  have hh0 := Rat.mul_nonneg ht hh
  have hh1 := Rat.mul_le_mul_of_nonneg_right hb ht
  grind

abbrev Atom := Rat × Rat

def s0 : List Atom → Rat
  | [] => 0
  | a :: xs => a.1+s0 xs

def s1 : List Atom → Rat
  | [] => 0
  | a :: xs => a.1*a.2+s1 xs

def s2 : List Atom → Rat
  | [] => 0
  | a :: xs => a.1*a.2*a.2+s2 xs

def sq (c : Rat) : List Atom → Rat
  | [] => 0
  | a :: xs => a.1*((a.2-c)*(a.2-c)) + sq c xs

theorem squareExpand (c : Rat) (xs : List Atom) :
    sq c xs = s2 xs-2*c*s1 xs+c*c*s0 xs := by
  induction xs with
  | nil => simp [sq,s0,s1,s2]; grind
  | cons a xs ih => simp only [sq,s0,s1,s2,ih]; grind

theorem mulSelfNonnegative (x : Rat) : 0 ≤ x*x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have h'' := Rat.mul_nonneg h' h'
    grind

theorem squareNonnegative (c : Rat) (xs : List Atom)
    (hw : ∀ a ∈ xs, 0 ≤ a.1) : 0 ≤ sq c xs := by
  induction xs with
  | nil => change (0 : Rat) ≤ 0; grind
  | cons a xs ih =>
    exact Rat.add_nonneg (Rat.mul_nonneg (hw a (by simp))
        (mulSelfNonnegative (a.2-c))) (ih (by
          intro b hb
          exact hw b (List.mem_cons_of_mem a hb)))

theorem weightedCauchy (xs : List Atom)
    (hw : ∀ a ∈ xs, 0 ≤ a.1) (hs : 0 < s0 xs) :
    s1 xs * s1 xs ≤ s0 xs * s2 xs := by
  have hz : s0 xs ≠ 0 := by grind
  let c := s1 xs / s0 xs
  have hc : c*s0 xs=s1 xs := Rat.div_mul_cancel hz
  have hn := Rat.mul_nonneg (show 0 ≤ s0 xs by grind) (squareNonnegative c xs hw)
  have he : s0 xs * sq c xs = s0 xs*s2 xs-s1 xs*s1 xs := by
    rw [squareExpand]
    calc
      s0 xs * (s2 xs - 2*c*s1 xs + c*c*s0 xs) =
          s0 xs*s2 xs - 2*(c*s0 xs)*s1 xs+(c*s0 xs)*(c*s0 xs) := by grind
      _ = s0 xs*s2 xs-s1 xs*s1 xs := by rw [hc]; grind
  rw [he] at hn
  grind

def moment (n : Nat) : List Atom → Rat
  | [] => 0
  | a :: xs => a.1*a.2^n+moment n xs

def tilt (n : Nat) (xs : List Atom) : List Atom :=
  xs.map fun a => (a.1*a.2^n,a.2)

theorem tiltSums (n : Nat) (xs : List Atom) :
    s0 (tilt n xs) = moment n xs ∧
    s1 (tilt n xs) = moment (n+1) xs ∧
    s2 (tilt n xs) = moment (n+2) xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    rcases ih with ⟨h0,h1,h2⟩
    constructor
    · simpa only [tilt,List.map_cons,s0,moment] using
        congrArg (fun h => a.1*a.2^n+h) h0
    constructor
    · change (a.1*a.2^n)*a.2+s1 (tilt n xs) =
        a.1*a.2^(n+1)+moment (n+1) xs
      rw [h1, Rat.pow_succ]
      grind
    · change (a.1*a.2^n)*a.2*a.2+s2 (tilt n xs) =
        a.1*a.2^(n+2)+moment (n+2) xs
      rw [h2, show n+2=(n+1)+1 by omega, Rat.pow_succ, Rat.pow_succ]
      grind

theorem logConvexFiniteMoments (n : Nat) (xs : List Atom)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2) (hp : 0 < moment n xs) :
    moment (n+1) xs * moment (n+1) xs ≤ moment n xs * moment (n+2) xs := by
  obtain ⟨h0,h1,h2⟩ := tiltSums n xs
  have hw : ∀ a ∈ tilt n xs, 0 ≤ a.1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact Rat.mul_nonneg (h b hb).1 (Rat.pow_nonneg (h b hb).2)
  have hc := weightedCauchy (tilt n xs) hw (h0 ▸ hp)
  simpa only [h0,h1,h2] using hc

theorem tiltedMeanShiftIdentity (a g gp y : Rat) (h : y-a*g=gp) :
    y = a*g+gp := by grind

theorem minimumIndexWindow (t a n d e : Rat)
    (hl : t ≤ n+a+1/2+d) (hu : n+a-1/2+e ≤ t) :
    t-a-1/2-d ≤ n ∧ n ≤ t-a+1/2-e := by grind

theorem simplePilotConstant :
    (((1/3 : Rat)^2+(1/4 : Rat)^2)/(1-(1/2 : Rat)^2)) = 25/108 := by cbv

theorem threePilotConstant :
    ((1/3 : Rat)^2/(1-(1/2 : Rat)^2)^4+
      (1/3 : Rat)^2/(1-(1/2 : Rat)^2)^4) = 512/729 := by cbv

#print axioms geomCleared
#print axioms resolventRemainderNumerator
#print axioms resolventRemainder
#print axioms separateLaplaceKernel
#print axioms shiftReciprocal
#print axioms reciprocalDifference
#print axioms schurThree
#print axioms traceGapTwo
#print axioms traceGapThree
#print axioms vertexCouplings
#print axioms vertexSecondOrder
#print axioms vertexErrorEnvelope
#print axioms squareExpand
#print axioms mulSelfNonnegative
#print axioms squareNonnegative
#print axioms weightedCauchy
#print axioms tiltSums
#print axioms logConvexFiniteMoments
#print axioms tiltedMeanShiftIdentity
#print axioms minimumIndexWindow
#print axioms simplePilotConstant
#print axioms threePilotConstant

end PilotLowSNR
