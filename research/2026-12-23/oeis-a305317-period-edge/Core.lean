import Lean

/- Exact rational/finite algebra only. No real spectral theorem, stable
   norm counting, or analytic/logarithmic asymptotic is formalized here. -/
namespace MarkoffPeriodEdge

structure M where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq

def mul (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d,
   x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def tr (x : M) : Rat := x.a+x.d
def det (x : M) : Rat := x.a*x.d-x.b*x.c
def adj (x : M) : M := ⟨x.d,-x.b,-x.c,x.a⟩
def digit (n : Rat) : M := ⟨n,1,1,0⟩
def A : M := mul (digit 1) (digit 1)
def B : M := mul (digit 2) (digit 2)

theorem detMul (x y : M) : det (mul x y) = det x * det y := by
  simp only [det,mul]; grind

theorem traceCycle (x y : M) : tr (mul x y) = tr (mul y x) := by
  simp only [tr,mul]; grind

theorem traceExchange (x y : M) :
    tr (mul x y) + tr (mul x (adj y)) = tr x * tr y := by
  simp only [tr,mul,adj]; grind

theorem traceLeftRay (x y : M) :
    tr (mul x (mul x y)) = tr x * tr (mul x y) - det x * tr y := by
  simp only [tr,mul,det]; grind

theorem traceRightRay (x y : M) :
    tr (mul (mul x y) y) = tr y * tr (mul x y) - det y * tr x := by
  simp only [tr,mul,det]; grind

theorem startingTraces : tr A = 3 ∧ tr B = 6 ∧ tr (mul A B) = 15 := by simp only [A, B, tr, mul, digit]; grind
theorem startingDeterminants : det A = 1 ∧ det B = 1 := by simp only [A, B, det, mul, digit]; grind

theorem baseParabolic : tr (mul (mul (mul A B) (adj A)) (adj B)) = -2 := by simp only [A, B, tr, mul, digit, adj]; grind

theorem vieta (x y z : Rat)
    (h : x*x+y*y+z*z=3*x*y*z) :
    x*x+y*y+(3*x*y-z)*(3*x*y-z)=3*x*y*(3*x*y-z) := by grind

theorem cyclicCommutatorDiagonal
    (l m u v w z : Rat) (hl : l*m=1) (hz : u*z-v*w=1) :
    tr (mul (mul (mul (⟨l,0,0,m⟩ : M) ⟨u,v,w,z⟩)
      ⟨m,0,0,l⟩) (adj ⟨u,v,w,z⟩)) = 2-(l-m)*(l-m)*v*w := by
  simp only [tr,mul,adj]; grind

theorem projectiveDifference (u v w z s : Rat)
    (h : u*z-v*w=1) :
    u*(w+z*s)-w*(u+v*s)=s := by grind

theorem projectiveScaledDifference (u v w z s r t : Rat)
    (h : u*z-v*w=1) (ht : t*(u+v*s)=r*(w+z*s)) :
    (u*t-r*w)*(u+v*s)=r*s := by grind

theorem projectiveUpper (u v w z s : Rat)
    (h : u*z-v*w=1) :
    z*(u+v*s)-v*(w+z*s)=1 := by grind

theorem projectiveLeadingCoefficient (u v w r c : Rat) (h : c*u=w) :
    (v*c*r)*u=v*w*r := by grind

theorem positiveBlockEntry (u v w z r : Rat)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) :
    0 < u ∧ 0 < v ∧ 0 < r*w ∧ 0 < r*z := by
  exact ⟨hu,hv,Rat.mul_pos hr hw,Rat.mul_pos hr hz⟩

theorem detGapBlock (u v w z r : Rat) :
    det ⟨u,v,r*w,r*z⟩ = r*(u*z-v*w) := by
  simp only [det]; grind

theorem fareyDistance (q p q0 p0 q1 p1 k r : Rat)
    (hq : q=k*q0+r*q1) (hp : p=k*p0+r*p1)
    (h : p1*q0-p0*q1=1) :
    p*q0-p0*q=r := by grind

theorem fareyMediant (q p q0 p0 q1 p1 : Rat)
    (hq : q=q0+q1) (hp : p=p0+p1)
    (h : p1*q0-p0*q1=1) :
    p*q0-p0*q=1 ∧ p1*q-p*q1=1 := by grind

theorem tangentInterpolation (q k r q0 q1 a b : Rat)
    (hq : q=k*q0+r*q1) :
    (k*a+r*b)*q0=q*a+r*(q0*b-q1*a) := by grind

theorem floorGapBlend (u v r s : Nat) (h : s ≤ r) :
    (r-s)*u+s*v+s*u=r*u+s*v := by
  have h0 : r-s+s=r := by omega
  calc
    _ = (r-s+s)*u+s*v := by rw [Nat.add_mul]; omega
    _ = _ := by rw [h0]

theorem repeatedCountsPrimitive (q p k s t : Nat)
    (h₁ : q = s*k) (h₂ : p = t*k) (h : Nat.gcd p q = 1) : k=1 := by
  have dp : k ∣ p := ⟨t, by rw [h₂, Nat.mul_comm]⟩
  have dq : k ∣ q := ⟨s, by rw [h₁, Nat.mul_comm]⟩
  have dg := Nat.dvd_gcd dp dq
  rw [h] at dg
  exact Nat.dvd_one.mp dg

theorem doubledShiftParity {i j d n : Nat}
    (hi : i % 2 = 1) (hj : j % 2 = 1)
    (h : i+d = j+2*n) : d % 2 = 0 := by omega

theorem tailQuadraticExact (x : Rat) :
    (1-(1-x)^2) - 2*x = -x*x := by grind

end MarkoffPeriodEdge

#print axioms MarkoffPeriodEdge.detMul
#print axioms MarkoffPeriodEdge.traceCycle
#print axioms MarkoffPeriodEdge.traceExchange
#print axioms MarkoffPeriodEdge.traceLeftRay
#print axioms MarkoffPeriodEdge.traceRightRay
#print axioms MarkoffPeriodEdge.startingTraces
#print axioms MarkoffPeriodEdge.startingDeterminants
#print axioms MarkoffPeriodEdge.baseParabolic
#print axioms MarkoffPeriodEdge.vieta
#print axioms MarkoffPeriodEdge.cyclicCommutatorDiagonal
#print axioms MarkoffPeriodEdge.projectiveDifference
#print axioms MarkoffPeriodEdge.projectiveScaledDifference
#print axioms MarkoffPeriodEdge.projectiveUpper
#print axioms MarkoffPeriodEdge.projectiveLeadingCoefficient
#print axioms MarkoffPeriodEdge.positiveBlockEntry
#print axioms MarkoffPeriodEdge.detGapBlock
#print axioms MarkoffPeriodEdge.fareyDistance
#print axioms MarkoffPeriodEdge.fareyMediant
#print axioms MarkoffPeriodEdge.tangentInterpolation
#print axioms MarkoffPeriodEdge.floorGapBlend
#print axioms MarkoffPeriodEdge.repeatedCountsPrimitive
#print axioms MarkoffPeriodEdge.doubledShiftParity
#print axioms MarkoffPeriodEdge.tailQuadraticExact
