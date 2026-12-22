import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace AffineGolf

theorem leaveCount (q : Int) : q*(q-2)-1-(q+1)*(q-3)=2 := by
  simp [Int.mul_sub, Int.add_mul] <;> omega

theorem roomBounds (q : Int) (h : 6 ≤ q) : (q+2)*(q-3) > q*(q-2)-1 := by
  simp [Int.mul_sub, Int.add_mul] <;> omega

theorem incidentLines (q d h u s x : Int) (hu : u=q+1-h)
    (hs : s+u*d=q*d+q*x) : s=(h-1)*d+q*x := by
  rw [hu] at hs
  simp [Int.sub_mul, Int.add_mul] at hs ⊢
  omega

theorem lineConverse (q d h s u : Int)
    (hs : q * s = q * u + (h-1)*(q*d)-q*((h-1)*d)) (hq : q ≠ 0) : s=u := by
  rw [Int.mul_comm q u] at hs
  rw [← Int.mul_assoc, Int.mul_comm (h-1) q, Int.mul_assoc, Int.mul_comm u q] at hs
  have hz : q * s = q*u := by omega
  exact Int.eq_of_mul_eq_mul_left hq hz

theorem projectionFD3 (a b c d e f g h : Int) :
   h-g-f-e+d+c+b-a = (h-g)-(f-d)-((e-c)-(b-a)) := by omega

theorem orderTwoFD2 (a b : Int) : (a-b)-(b-a) = -2*(b-a) := by omega
theorem orderTwoFD3 (a b : Int) :
    ((b-a)-(a-b))-((a-b)-(b-a))=4*(b-a) := by omega

theorem mixedMass (q t k : Int) (hs : k = q-2) (hm : t+k=q) : t=2 := by omega
theorem repeatedSameLine (q k i : Int) (hk : k=q-2) (hi : 2*k-q ≤ i) (hq : 6 ≤ q) :
  2 ≤ i := by omega
theorem mixedDirectionShort (q a b c : Int) (h : 7 ≤ q)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) : a+b+c<q := by omega
theorem cliqueFourDirections : 3 + 3 * 2 = 9 := by decide
theorem quadraticLowAverage (j : Nat) (hj : 5 ≤ j) : 2*(2*j+1) < j*j := by
  have hprod := Nat.mul_le_mul_right j hj
  omega

def players (q : Nat) : List (Nat × Nat) :=
  (List.range (q-2)).flatMap fun a => (List.range q).map fun b => (a,b)
def label7 (s : Nat) (p : Nat × Nat) : Nat := (p.2+s*p.1)%7
def xtime (a : Nat) : Nat := if 2*a < 8 then 2*a else Nat.xor (2*a) 11
def mul8 (a b : Nat) : Nat :=
  Nat.xor (if b%2=1 then a else 0)
    (Nat.xor (if b/2%2=1 then xtime a else 0)
      (if b/4%2=1 then xtime (xtime a) else 0))
def label8 (s : Nat) (p : Nat × Nat) : Nat := Nat.xor p.2 (mul8 s p.1)
def valid (q : Nat) (label : Nat → (Nat × Nat) → Nat) : Bool :=
  let ps := players q
  let ss := List.range q
  ss.all (fun s => ss.all (fun b => (ps.filter (fun p => label s p == b)).length == q-2)) &&
  ps.all (fun p => ps.all (fun t => p == t ||
     (ss.filter (fun s => label s p == label s t)).length ≤ 1))

theorem sevenRounds : valid 7 label7 = true := by decide
theorem eightRounds : valid 8 label8 = true := by decide
theorem field8Distribute :
  (List.range 8).all (fun a => (List.range 8).all (fun b => (List.range 8).all (fun c =>
    mul8 a (Nat.xor b c) == Nat.xor (mul8 a b) (mul8 a c)))) = true := by decide
theorem field8Nonzero :
  (List.range 7).all (fun a => (List.range 7).all (fun b => mul8 (a+1) (b+1) != 0)) = true := by decide
theorem field8Orbit : [2,3,6,7,4,5].map (fun a => (Nat.xor a 1, (List.range 8).find? (fun b => mul8 a b == 1))) =
  [(3,some 5),(2,some 6),(7,some 3),(6,some 4),(5,some 7),(4,some 2)] := by decide

def qprof (a c z : Nat) : Nat := (a*z*z+c)%7
def qsum (a c : Nat) : Nat := ((List.range 7).map fun z => qprof a c z).sum

theorem smallestQuadraticProfile :
  (List.range 6).all (fun j => (List.range 7).all (fun c => 14 ≤ qsum (j+1) c)) = true := by decide

def a7 (l j : Nat) : List Nat := [(l-1)*j%7,l*(8-l)*j%7,(7-l)*j%7,j]
def profileOptions (a : Nat) : List Nat := (List.range 7).filter fun c => qsum a c == 14
def tuples (ls : List (List Nat)) : List (List Nat) :=
  match ls with | [] => [[]] | l::t => l.flatMap (fun c => (tuples t).map (c :: ·))
def sumProfile (aa cc : List Nat) (l x y : Nat) : Nat :=
  (List.zipWith (fun ac z => qprof ac.1 ac.2 z) (aa.zip cc) [x,y,(x+y)%7,(x+l*y)%7]).sum
def candidateCount (l : Nat) : Nat :=
  (List.range 6).foldl (fun total i =>
    let aa := a7 l (i+1)
    total + ((tuples (aa.map profileOptions)).filter fun cc =>
      cc.sum % 7 == 6 &&
      ((List.range 7).all fun x => (List.range 7).all fun y =>
        let s := sumProfile aa cc l x y
        s == 6 || s == 13)).length) 0
theorem normalizedQuadraticCounts : [2,3,4,5,6].map candidateCount = [12,12,12,12,12] := by decide

def bit (x i : Nat) : Nat := x / 2^i % 2
def rectangle (x y : Nat) : Bool := bit x 2 == 0 && bit y 2 == 0
def rectangleStar (i a x y : Nat) : Bool :=
  let k := if i=0 then x else if i=1 then y else Nat.xor x y
  k == a && !rectangle x y
theorem rectLongShort :
  ((List.range 3).map fun i => (List.range 8).map fun a =>
    ((List.range 8).flatMap fun x => (List.range 8).filter fun y =>
      rectangleStar i a x y).length) = List.replicate 3 [4,4,4,4,8,8,8,8] := by decide

def cols (a : Nat) : List Nat := (List.range 4).map (bit a)
def rows2 : List Nat := (List.range 16).filter fun a => (cols a).sum == 2
def balances (xs : List Nat) : Bool := (List.range 4).all fun j =>
  (xs.map fun x => bit x j).sum == 2
theorem rectangleMatrixCount : ((tuples (List.replicate 4 rows2)).filter balances).length = 90 := by decide
theorem rectangleTotalCount : 3 * ((tuples (List.replicate 4 rows2)).filter balances).length = 270 := by decide

theorem stripeSmallCounts :
  ((3+3*(7*6/2)+6*7), (3+6*(7*6/2)+6*7), (1+3*(7*6/2))) = (108,171,64) ∧
  ((3+3*(8*7/2)+6*8), (3+6*(8*7/2)+6*8), (1+3*(8*7/2))) = (135,219,85) := by decide

#print axioms leaveCount
#print axioms roomBounds
#print axioms incidentLines
#print axioms lineConverse
#print axioms projectionFD3
#print axioms orderTwoFD2
#print axioms orderTwoFD3
#print axioms mixedMass
#print axioms repeatedSameLine
#print axioms mixedDirectionShort
#print axioms cliqueFourDirections
#print axioms quadraticLowAverage
#print axioms sevenRounds
#print axioms eightRounds
#print axioms field8Distribute
#print axioms field8Nonzero
#print axioms field8Orbit
#print axioms smallestQuadraticProfile
#print axioms normalizedQuadraticCounts
#print axioms rectLongShort
#print axioms rectangleMatrixCount
#print axioms rectangleTotalCount
#print axioms stripeSmallCounts

end AffineGolf
