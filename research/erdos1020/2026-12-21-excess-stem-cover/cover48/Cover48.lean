import Std
namespace ExcessStem48
set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

theorem excluded_outer_gap (t : Int) (h0 : 5 ≤ t) (h1 : t ≤ 39) :
   387 ≤ (48-t)*(4+t) := by
  have p := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ 39-t by omega)
  have e : (48-t)*(4+t)-387=(t-5)*(39-t) := by grind
  omega

theorem hall_threshold (B q : Int) (h0 : 1 ≤ q) (h1 : q ≤ B) :
    B ≤ q*(B+1-q) := by
  have p := Int.mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ B-q by omega)
  have e : q*(B+1-q)-B=(q-1)*(B-q) := by grind
  omega

def nc (n k : Nat) : Nat :=
  if n < k then 0 else
    ((List.range k).foldl (fun a i => a*(n-i)) 1) /
    ((List.range k).foldl (fun a i => a*(i+1)) 1)
def multiple : Nat := 2520
def outsideLayer (i : Nat) : Nat := nc 176 (5-i)
def scale : Nat := multiple * outsideLayer 1
def excess : Nat := 44*multiple*
  ((List.range 4).map fun j => nc 8 (j+2)*outsideLayer (j+2)).sum
def score : Nat := 352*scale+excess
theorem arithmetic_peak :
    excess*125425 = scale*3697768 ∧ 381*scale < score ∧ score < 382*scale ∧
    (List.range 8).all (fun i => multiple % (i+1) == 0) = true := by decide +kernel

def pairC (n : Nat) : Nat := nc n 2*outsideLayer 2
def tripleC (n : Nat) : Nat := nc n 3*outsideLayer 3
def pay (e q V z C j : Nat) : Nat := Id.run do
  let F := e-j
  let v := V-2*j
  let base := F*pairC v
  let p := if q == 2 then max base (min ((e-1)*pairC V) (e*pairC (V-2))) else base
  let hi := ((List.range 3).map fun jj =>
    let i := jj+3
    if 2*j+i*(q-j) ≤ z && i*(q-j) ≤ v then
      (multiple/(q-j))*F*nc v i*outsideLayer i else 0).sum
  let split := if j+1 == q && 2*j+6 ≤ z && 6 ≤ v then (multiple/2)*C*tripleC v else 0
  return multiple*p + hi + split
def clears (W e q V z C : Nat) : Bool :=
  decide (1 ≤ q ∧ q ≤ e ∧ 2*q ≤ z ∧ z ≤ V) &&
  (List.range q).all fun j => decide (score < W+pay e q V z C j)

def allowedHall (B C E u b : Nat) : Bool :=
  decide (C ≤ B) && (List.range C).all (fun j => decide
    (E < (j+1)*(B-j) ∨ u+j ≤ b))

def prior (R b k p : Nat) : Nat :=
  (List.range p).foldl (fun a j =>
    let i := j+1
    min a ((k-p+i)*(R-min i b)+(p-i)*(R-b))) (k*R)
def mode (t h E b k p z : Nat) : Bool := Id.run do
  let R := 48-t
  let C := 44-h
  let e := h-t
  let W := scale*(R*h+E)
  if k == p then
    return allowedHall (R-z) C E z b && clears W e (e-3) (R-k) z C
  let lo := prior R b k p
  if E < lo then return z == 0
  return allowedHall (R-p-z) (C-k) (E-lo) (p+z) b &&
     clears W e (e-3+k-p) (R-p) z (C-k)

def shapes (R E b : Nat) : List (Nat × Nat) :=
  (0,0) :: (List.range (E/(R-b))).flatMap (fun i =>
     (List.range (i+1)).map fun j => (i+1,j+1))

def single (t h E b : Nat) (zs : List Nat) : Bool :=
  decide (b < 48-t) && (let ps := shapes (48-t) E b
    ps.length == zs.length && (ps.zip zs).all fun ((k,p),z) => mode t h E b k p z)

abbrev Segment := Nat × Nat × List Nat
abbrev Band := Nat × Nat × List Segment
def table : List Band := [
  (0,4,[(40,0,[8]),(1,0,[7]),(1,0,[6]),(19,6,[6,6]),(3,4,[4,4]),(24,3,[3,3]),(6,4,[3,3,0,3]),(38,3,[2,2,9,2]),(1,4,[2,2,8,2,0,0,2]),(1,4,[2,2,7,2,0,0,2]),(1,4,[2,2,6,2,0,0,2]),(1,4,[2,2,5,2,0,0,2]),(1,4,[2,2,4,2,0,0,2]),(4,5,[3,3,4,3,0,9,3]),(27,5,[3,3,4,3,10,9,3]),(4,5,[2,2,4,2,10,9,2]),(2,5,[2,2,4,2,10,9,2,0,0,0,2]),(1,5,[2,2,4,2,10,8,2,0,0,0,2]),(1,5,[2,2,4,2,10,7,2,0,0,0,2]),(1,5,[2,2,4,2,10,6,2,0,0,0,2]),(1,5,[2,2,4,2,10,5,2,0,0,0,2]),(1,6,[3,3,4,3,9,4,3,0,0,9,3]),(1,6,[3,3,4,3,8,4,3,0,0,9,3]),(1,6,[3,3,4,3,7,4,3,0,0,9,3]),(1,6,[3,3,4,3,6,4,3,0,0,9,3]),(6,7,[4,4,5,4,6,5,4,0,10,9,4]),(2,7,[4,4,5,4,6,5,4,11,10,9,4])]),
  (0,5,[(39,0,[9]),(1,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(42,4,[4,4]),(8,5,[4,4,0,4]),(32,5,[4,4,10,4]),(5,6,[4,4,10,4,0,0,4]),(1,6,[4,4,9,4,0,0,4]),(1,6,[4,4,8,4,0,0,4]),(1,6,[4,4,7,4,0,0,4]),(1,6,[4,4,6,4,0,0,4]),(6,7,[5,5,6,5,0,10,5]),(1,7,[5,5,6,5,11,10,5])]),
  (0,6,[(38,0,[10]),(1,0,[9]),(1,0,[8]),(1,0,[7]),(1,0,[6]),(40,6,[6,6]),(12,7,[6,6,0,6])]),
  (0,7,[(37,0,[11]),(1,0,[10]),(1,0,[9]),(1,0,[8]),(6,8,[8,8])]),
  (1,5,[(39,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(1,0,[3]),(7,3,[3,3]),(37,2,[2,2]),(4,3,[2,2,0,2]),(37,3,[2,2,9,2]),(1,4,[2,2,8,2,0,0,2]),(1,4,[2,2,7,2,0,0,2]),(1,4,[2,2,6,2,0,0,2]),(1,4,[2,2,5,2,0,0,2]),(1,4,[2,2,4,2,0,0,2]),(4,5,[3,3,4,3,0,9,3]),(9,5,[3,3,4,3,10,9,3])]),
  (1,6,[(38,0,[9]),(1,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(41,4,[4,4]),(8,5,[4,4,0,4]),(8,5,[4,4,10,4])]),
  (1,7,[(37,0,[10]),(1,0,[9]),(1,0,[8]),(1,0,[7]),(1,0,[6]),(12,6,[6,6])]),
  (1,8,[(6,0,[11])]),
  (2,6,[(38,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(1,0,[3]),(1,0,[2]),(42,2,[2,2]),(4,3,[2,2,0,2]),(16,3,[2,2,9,2])]),
  (2,7,[(37,0,[9]),(1,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(18,4,[4,4])]),
  (2,8,[(14,0,[10])]),
  (3,7,[(37,0,[8]),(1,0,[7]),(1,0,[6]),(1,0,[5]),(1,0,[4]),(1,0,[3]),(1,0,[2]),(24,2,[2,2])]),
  (3,8,[(22,0,[9])]),
  (4,8,[(30,0,[8])])
]
def coverBand (row : Band) : Bool := Id.run do
   let (t,h,rs) := row
   let (pos,valid) := rs.foldl (fun (pos,valid) (n,b,zs) =>
     (pos+n, valid && (List.range n).all fun d => single t h (pos+d) b zs)) (0,true)
   return valid && pos == 1+381-(48-t)*h

def shapePairs : List (Nat × Nat) :=
  (List.range 5).flatMap (fun t =>
    ((List.range 9).filter fun h => decide (4+t ≤ h ∧ (48-t)*h ≤ 381)).map fun h => (t,h))
theorem exact_profile_domain :
    table.map (fun (t,h,_) => (t,h)) = shapePairs ∧
    (table.map (fun (_,_,rs) => rs.length)).sum = 116 := by decide +kernel

theorem band0 : coverBand table[0]! = true := by decide +kernel
theorem band1 : coverBand table[1]! = true := by decide +kernel
theorem band2 : coverBand table[2]! = true := by decide +kernel
theorem band3 : coverBand table[3]! = true := by decide +kernel
theorem band4 : coverBand table[4]! = true := by decide +kernel
theorem band5 : coverBand table[5]! = true := by decide +kernel
theorem band6 : coverBand table[6]! = true := by decide +kernel
theorem band7 : coverBand table[7]! = true := by decide +kernel
theorem band8 : coverBand table[8]! = true := by decide +kernel
theorem band9 : coverBand table[9]! = true := by decide +kernel
theorem band10 : coverBand table[10]! = true := by decide +kernel
theorem band11 : coverBand table[11]! = true := by decide +kernel
theorem band12 : coverBand table[12]! = true := by decide +kernel
theorem band13 : coverBand table[13]! = true := by decide +kernel

#print axioms excluded_outer_gap
#print axioms hall_threshold
#print axioms arithmetic_peak
#print axioms exact_profile_domain
#print axioms band0
#print axioms band1
#print axioms band2
#print axioms band3
#print axioms band4
#print axioms band5
#print axioms band6
#print axioms band7
#print axioms band8
#print axioms band9
#print axioms band10
#print axioms band11
#print axioms band12
#print axioms band13
end ExcessStem48
