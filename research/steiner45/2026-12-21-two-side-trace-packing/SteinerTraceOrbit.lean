import Std

namespace SteinerTraceOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def xImage (g j : Nat) : Nat :=
  let a := g / 9
  let b := (g/3) % 3
  let c := g % 3
  let u := j / 3
  let v := j % 3
  3 * ((u+b)%3) + (v+c+a*u)%3

def yImage (g j : Nat) : Nat :=
  let a := g / 9
  let b := (g/3) % 3
  let c := g % 3
  let u := j / 3
  let v := j % 3
  3 * ((u+a)%3) + ((v+c+9-(a+u)*b)%3)

def image (g j : Nat) : Nat :=
  if j<9 then xImage g j else 9 + yImage g (j-9)

def dev (g A : Nat) : Nat :=
  (((List.range 18).filter A.testBit).map (fun j => 2^(image g j))).sum

def inter (A B : Nat) : Nat :=
  (List.range 18).countP (A &&& B).testBit

def witness : List Nat := [13839, 14130, 38700, 39649, 39987, 40078]

def developed (A : Nat) : List Nat :=
  (List.range 27).map (fun g => dev g A)

theorem witnessTypes :
  witness.all (fun A => (List.range 9).countP A.testBit == 4 &&
    (List.range 9).countP (fun j => A.testBit (j+9)) == 4) = true := by decide

theorem witnessOrbits :
  (witness.flatMap developed).eraseDups.length = 162 := by decide

theorem witnessAnchorOverlap :
  witness.all (fun A => (witness.flatMap developed).all
      (fun B => A == B || inter A B < 6)) = true := by decide

theorem layerCounts : 336-6=330 ∧ 413+27*(84+330)=11591 ∧
    336-3=333 ∧ 413+27*(84+333)=11672 := by decide

#print axioms witnessTypes
#print axioms witnessOrbits
#print axioms witnessAnchorOverlap
#print axioms layerCounts

end SteinerTraceOrbit
