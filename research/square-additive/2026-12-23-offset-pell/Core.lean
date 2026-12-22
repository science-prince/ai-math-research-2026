import Init
namespace SquareAdditiveOffset

theorem factor_contract (u v w t : Int) (hs : u*u+v*v=w*w) (ht : v*v-u*u=t) :
    (v-u)*(v+u)=t ∧ (v-u)*(v-u)+(v+u)*(v+u)=2*(w*w) := by
  constructor <;> grind

theorem cross_mean (u v U V w W c : Int) (hd : v*v-u*u=V*V-U*U)
    (hp : u*u+v*v=w*w) (hP : U*U+V*V=W*W)
    (hc : u*u+V*V=c*c) :
    U*U+v*v=c*c ∧ w*w+W*W=2*(c*c) := by
  constructor <;> omega

theorem congruent_equation (u v w t : Int) (h : u*u+v*v=w*w) (ht : v*v-u*u=t) :
    (w*w)*((w*w)*(w*w)-t*t)=(2*u*v*w)*(2*u*v*w) := by
  have h1 : w*w-t=2*(u*u) := by omega
  have h2 : w*w+t=2*(v*v) := by omega
  calc
    _ = (w*w)*((w*w-t)*(w*w+t)) := by grind
    _ = (2*u*v*w)*(2*u*v*w) := by rw [h1,h2]; grind

theorem triangle_identity (x t : Int) :
    (x*x-t*t)*(x*x-t*t)+(2*t*x)*(2*t*x)=(x*x+t*t)*(x*x+t*t) := by
  grind

theorem pell_norm_mult (a b c d : Int) :
    (a*c+2*b*d)*(a*c+2*b*d)-2*(a*d+b*c)*(a*d+b*c) =
      (a*a-2*b*b)*(c*c-2*d*d) := by
  grind

theorem euclid_contract (m n : Int) :
    (m*m-n*n)*(m*m-n*n) - (2*m*n)*(2*m*n) =
      (2*m*m-(m+n)*(m+n))*(m*m+2*m*n-n*n) := by
  grind

theorem euclid_bounds (m n : Int) (hn : 0<n) (hm : n<m) :
    m*m<m*m+2*m*n-n*n ∧ (m+n)*(m+n)<2*(m*m+2*m*n-n*n) := by
  have h1 : 0<n*(2*m-n) := Int.mul_pos hn (by omega)
  have h2 : 0<(m-n)*(m+3*n) := Int.mul_pos (by omega) (by omega)
  constructor <;> grind

def sqResidues (p : Nat) : List Nat :=
  ((List.range p).map (fun x => (x*x)%p)).eraseDups

def sqOK (p x : Nat) : Bool := (sqResidues p).contains (x%p)

def verts (p t : Nat) : List Nat :=
  (sqResidues p).filter (fun x => sqOK p (x+t) && sqOK p (2*x+t))

def okWith (p t x : Nat) (s : List Nat) : Bool :=
  s.all (fun y => sqOK p (x+y+t))

def good (t : Nat) (s : List Nat) : Bool :=
  !(t == 0 && s.all (· == 0))

def grow (p t : Nat) (s : List Nat) (next : List Nat) : Nat → List (List Nat)
  | 0 => if good t s then [s] else []
  | k+1 => next.flatMap (fun x =>
      if okWith p t x s then grow p t (x::s) (next.filter (· ≥ x)) k else [])

def forced (p t x : Nat) (s : List Nat) : Bool :=
  x == 0 || (x+t)%p == 0 || s.any (fun y => (x+y+t)%p == 0)

def costs (p t : Nat) (s : List Nat) : List Nat → Nat
  | [] => 0
  | x::tail =>
      (tail.filter (· == x)).length * (if forced p t x s then 2 else 1) +
      costs p t s tail

def minCost (p t : Nat) : Nat :=
  let S := grow p t [] (verts p t) 4
  S.foldl (fun a s => min a (costs p t s s)) 99

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_3 : (minCost 3 0, minCost 3 1, minCost 3 2) = (99,12,12) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_5 : (minCost 5 0, minCost 5 1, minCost 5 2) = (99,4,12) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_7 : (minCost 7 0, minCost 7 1, minCost 7 3) = (3,12,12) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_11 : (minCost 11 0, minCost 11 1, minCost 11 2) = (99,3,3) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_13 : (minCost 13 0, minCost 13 1, minCost 13 2) = (99,4,4) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_17 : (minCost 17 0, minCost 17 1, minCost 17 3) = (1,2,4) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_19 : (minCost 19 0, minCost 19 1, minCost 19 2) = (99,3,3) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_23 : (minCost 23 0, minCost 23 1, minCost 23 5) = (1,3,3) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_43 : (minCost 43 0, minCost 43 1, minCost 43 2) = (99,1,1) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem costs_59 : (minCost 59 0, minCost 59 1, minCost 59 2) = (99,1,1) := by
  decide


theorem square_mul_multiple (p k : Int) :
    p*p ∣ (p*k)*(p*k) := by
  refine ⟨k*k, ?_⟩
  grind

theorem zero_cross_lift (a b c p u v : Int) (ha : a+c=u*u) (hb : b+c=v*v)
    (hu : p ∣ u) (hv : p ∣ v) : p*p ∣ a-b := by
  obtain ⟨k,rfl⟩ := hu
  obtain ⟨l,rfl⟩ := hv
  obtain ⟨s,hs⟩ := square_mul_multiple p k
  obtain ⟨t,ht⟩ := square_mul_multiple p l
  refine ⟨s-t,?_⟩
  calc
    a-b = (p*k)*(p*k)-(p*l)*(p*l) := by omega
    _ = (p*p)*s-(p*p)*t := by rw [hs,ht]
    _ = (p*p)*(s-t) := by grind

theorem offset_odd_orientation :
    ∀ u v : Fin 16, sqOK 16 (u.val*u.val+v.val*v.val) = true →
      (u.val*u.val+v.val*v.val)%2 = 1 →
      (u.val*u.val%16=0 ∧ v.val*v.val%8=1) ∨
      (u.val*u.val%8=1 ∧ v.val*v.val%16=0) := by
  decide

theorem universal_divisor_value :
    2^24 * 3^12 * 5^4 * 7^3 * 11^3 * 13^4 * 17 * 19^3 * 23 * 43 * 59 =
      (494377369227735936089798989578240000 : Nat) := by
  decide

end SquareAdditiveOffset
#print axioms SquareAdditiveOffset.factor_contract
#print axioms SquareAdditiveOffset.cross_mean
#print axioms SquareAdditiveOffset.congruent_equation
#print axioms SquareAdditiveOffset.triangle_identity
#print axioms SquareAdditiveOffset.pell_norm_mult
#print axioms SquareAdditiveOffset.euclid_contract
#print axioms SquareAdditiveOffset.euclid_bounds
#print axioms SquareAdditiveOffset.costs_3
#print axioms SquareAdditiveOffset.costs_5
#print axioms SquareAdditiveOffset.costs_7
#print axioms SquareAdditiveOffset.costs_11
#print axioms SquareAdditiveOffset.costs_13
#print axioms SquareAdditiveOffset.costs_17
#print axioms SquareAdditiveOffset.costs_19
#print axioms SquareAdditiveOffset.costs_23
#print axioms SquareAdditiveOffset.costs_43
#print axioms SquareAdditiveOffset.costs_59
#print axioms SquareAdditiveOffset.square_mul_multiple
#print axioms SquareAdditiveOffset.zero_cross_lift
#print axioms SquareAdditiveOffset.offset_odd_orientation
#print axioms SquareAdditiveOffset.universal_divisor_value
