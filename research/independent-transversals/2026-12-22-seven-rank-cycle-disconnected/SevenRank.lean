import Std

namespace SevenRank

def labels := List.range 7
def next (j : Nat) := (j+1)%7
def edgeOn (m j : Nat) : Bool := (m &&& (2^j)) != 0
def vertexOn (i v : Nat) : Bool := i == v || next i == v
def dis (i j : Nat) : Bool := !(vertexOn i j || vertexOn i (next j))
def chosen (m : Nat) := labels.filter (edgeOn m)
def wedges (m : Nat) := labels.filter fun i => edgeOn m i && edgeOn m (next i)
def matching2 (m : Nat) : Nat :=
  ((chosen m).flatMap fun i => (chosen m).filter fun j => i<j && dis i j).length
def matching3 (m : Nat) : Nat :=
  ((chosen m).flatMap fun i => ((chosen m).filter fun j => i<j && dis i j)
    |>.flatMap fun j => (chosen m).filter fun k => j<k && dis i k && dis j k).length
def clear1 (m : Nat) : Nat :=
  (labels.filter fun v => (chosen m).all fun i => vertexOn i v).length
def clear2 (m : Nat) : Nat :=
  (labels.flatMap fun u => labels.filter fun v => u<v &&
    (chosen m).all (fun i => vertexOn i u || vertexOn i v)).length
def residue (m : Nat) : Int :=
  8*(clear1 m : Int) - clear2 m - 35 + 30*(chosen m).length
    -21*matching2 m + 8*matching3 m
def wedgeRhs2 (m i : Nat) : Int :=
  let b := fun j => (if edgeOn m ((i+j)%7) then (1 : Int) else 0)
  52 -21*(b 2+b 6) + 4*b 2*b 6 - 30*(b 3+b 4+b 5)
def checkMask (m : Nat) : Bool :=
  if (wedges m).isEmpty then decide (residue m = 0)
  else (wedges m).all fun i => decide (2*residue m ≥ ((wedges m).length : Int)*wedgeRhs2 m i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem allMasks : (List.range 128).all checkMask = true := by decide +kernel

def rot (m t : Nat) : Nat :=
  ((labels.filter (edgeOn m)).map fun j => 2^((j+t)%7)).sum
def missingCover (m : Nat) : Bool :=
  labels.all fun i => !(edgeOn m i && edgeOn m (next i))
def prototypes : List Nat := [0,1,5,9,21]
def coverCheck (m : Nat) : Bool :=
  !missingCover m || prototypes.any fun v => labels.any fun t => m == rot v t
set_option maxRecDepth 10000 in
theorem everyTightShape : (List.range 128).all coverCheck = true := by decide +kernel

theorem wedgeExpectation (x y u : Rat) (hx : x ≤ 1/2) (hy : y ≤ 1/2) (hu : u ≤ 1) :
    1 ≤ 26-(21/2)*(x+y)+2*x*y-15*u := by
  have h := Rat.mul_nonneg (show 0 ≤ 1/2-x by grind) (show 0 ≤ 1/2-y by grind)
  grind

def f (a b c d e f g : Rat) : Rat :=
  560-120*(a+b+c+d+e+f+g) +
    21*(a*c+a*d+a*e+a*f+b*d+b*e+b*f+b*g+
      c*e+c*f+c*g+d*f+d*g+e*g) -
    2*(a*c*e+a*c*f+a*d*f+b*d*f+b*d*g+b*e*g+c*e*g)
def slope (c d e f : Rat) : Rat := -120+21*(c+d+e+f)-2*(c*e+c*f+d*f)

theorem increaseIdentity (a a' b c d e y z : Rat) :
    f a' b c d e y z-f a b c d e y z=(a'-a)*slope c d e y := by
  unfold f slope
  grind

theorem slopeUpper (c d e y : Rat) (hc : 0≤c) (hd : 0≤d)
    (he : 0≤e) (hy : 0≤y) (hcd : c+d≤2) (hey : e+y≤2) :
    slope c d e y ≤ -36 := by
  have h1:=Rat.mul_nonneg hc he
  have h2:=Rat.mul_nonneg hc hy
  have h3:=Rat.mul_nonneg hd hy
  unfold slope
  grind

theorem oneBlock (z : Rat) :
    f (1-z) (1+z) (1-z) (1+z) (1-z) (1+z) (1-z) =
      2*z*(z^2+16*z+21) := by unfold f; grind

theorem gapTwoFive (z y : Rat) :
    f (1-z) (1+z) (1-z) (1+z) (1-z) (1+y) (1-y) =
      2*z*(z^2+16*z+21) := by unfold f; grind

theorem gapThreeFour (z y : Rat) :
    f (1-z) (1+z) (1-z) (1+y) (1-y) (1+y) (1-y) =
      (15+2*z)*y^2 + 17*z^2 + 42*z := by unfold f; grind

theorem gapThreeTwoTwo (z y w : Rat) :
    f (1-z) (1+z) (1-z) (1+y) (1-y) (1+w) (1-w) =
      (15+2*z)*(y*w+z*(y-w)) + 17*z^2 + 42*z := by unfold f; grind

theorem sq_nonneg (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have q := Rat.mul_nonneg h h
    grind
  · have h' : 0 ≤ -x := by grind
    have q := Rat.mul_nonneg h' h'
    grind

theorem oneBlockLower (z : Rat) (h : 0≤z) :
    42*z ≤ 2*z*(z^2+16*z+21) := by
  have hz:=sq_nonneg z
  have h' := Rat.mul_nonneg h (show 0 ≤ z^2+16*z by grind)
  grind

theorem fourBlockLower (z y : Rat) (h : 0≤z) :
    42*z ≤ (15+2*z)*y^2 + 17*z^2 + 42*z := by
  have hz:=sq_nonneg z
  have hy:=sq_nonneg y
  have h' := Rat.mul_nonneg (show 0 ≤ 15+2*z by grind) hy
  grind

theorem twoTwoBlockLower (z y w : Rat) (hz : 0≤z) (hz1 : z≤1)
    (hw : -z≤w) (hy : y≤z) (hyw : w≤y) :
    42*z ≤ (15+2*z)*(y*w+z*(y-w)) + 17*z^2 + 42*z := by
  have hp : 0 ≤ y*w+z^2 := by
    by_cases h : 0 ≤ y
    · have h' := Rat.mul_nonneg h (show 0 ≤ w+z by grind)
      have h'' := Rat.mul_nonneg hz (show 0 ≤ z-y by grind)
      grind
    · have h' := Rat.mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ -w by grind)
      have h'' := sq_nonneg z
      grind
  have hc := Rat.mul_nonneg hz (show 0 ≤ y-w by grind)
  have h1 := Rat.mul_nonneg (show 0 ≤ 15+2*z by grind) (show 0 ≤ y*w+z*(y-w)+z^2 by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ 2-2*z by grind) (sq_nonneg z)
  grind

def coefficient (m : Nat) : Rat :=
  if m=1 then 4 else if m=2 then 15/4 else if m=3 then 10/3 else 11/4
def lowerEndpoint (m : Nat) : Rat := (m : Rat)/2
def upperEndpoint (m : Nat) : Rat := ((m*m : Nat) : Rat)/2
def endpointPairs (m : Nat) : List (Rat × Rat) :=
  [(coefficient m, lowerEndpoint m), (coefficient m, upperEndpoint m)]
def corners : List Nat → List (List (Rat × Rat))
  | [] => [[]]
  | m::ms => (endpointPairs m).flatMap fun x => (corners ms).map (fun ys => x::ys)
def linearSum (xs : List (Rat × Rat)) : Rat := (xs.map fun x => x.1*x.2).sum
def quadraticSum : List (Rat × Rat) → Rat
  | [] => 0
  | x::xs => x.2*(xs.map Prod.snd).sum + quadraticSum xs
def cornersGood (ms : List Nat) : Bool :=
  (corners ms).all fun xs => decide (1 ≤ linearSum xs - quadraticSum xs)
def shapes : Nat → Nat → Nat → List (List Nat)
  | 0, r, _ => if r==0 then [[]] else []
  | fuel+1, r, lo =>
    if r==0 then [[]] else
    (([1,2,3,4] : List Nat).filter fun m => lo≤m && m≤r).flatMap
      (fun m => (shapes fuel (r-m) m).map (fun ms => m::ms))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem componentCornerCertificate :
    (shapes 7 7 1).length = 11 ∧ (shapes 7 7 1).all cornersGood = true := by decide +kernel

theorem affineMinimum (k b lo x hi : Rat) (hlo : lo≤x) (hhi : x≤hi)
    (ha : 1≤k*lo+b) (hb : 1≤k*hi+b) :
    1≤k*x+b := by
  by_cases h : 0≤k
  · have h' := Rat.mul_nonneg h (show 0≤x-lo by grind)
    grind
  · have h' := Rat.mul_nonneg (show 0≤-k by grind) (show 0≤hi-x by grind)
    grind

theorem fiveTwoCore (r s : Rat) (hr : 0≤r) (hs : s≤2) :
    (15/4)*s ≤ 2*r+(15/4)*s-r*s := by
  have h := Rat.mul_nonneg hr (show 0≤2-s by grind)
  grind

theorem sixOneCore (u v : Rat) (h : v≤(35/12)*u) :
    (7/6)*u ≤ 7*u-2*v := by grind

theorem chordLoss (d t3 t4 : Rat) (ht : t4 ≤ d*t3)
    (ht4 : t4 ≤ 80*d^4) : t4-(1/4)*(d*t3) ≤ 60*d^4 := by grind

#print axioms chordLoss
#print axioms allMasks
#print axioms everyTightShape
#print axioms wedgeExpectation
#print axioms increaseIdentity
#print axioms slopeUpper
#print axioms oneBlock
#print axioms gapTwoFive
#print axioms gapThreeFour
#print axioms gapThreeTwoTwo
#print axioms oneBlockLower
#print axioms fourBlockLower
#print axioms twoTwoBlockLower
#print axioms componentCornerCertificate
#print axioms affineMinimum
#print axioms fiveTwoCore
#print axioms sixOneCore

end SevenRank
