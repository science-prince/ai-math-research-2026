import Std

namespace Steiner45QuotientSkeleton

abbrev Triple := List Nat
abbrev Tv := List Nat
abbrev Sys := Triple × Triple

def points : List Nat := List.range 15

def triples : List Triple :=
  points.flatMap fun i => points.flatMap fun j =>
    (points.filter fun k => i < j && j < k).map (fun k => [i,j,k])

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::ins x ys

def sort (l : List Nat) : List Nat :=
  l.foldl (fun s x => ins x s) []

def nub (l : List Nat) : List Nat :=
  l.foldl (fun s x => if s.contains x then s else x::s) []

def shift (q : Triple) (d : Nat) : Triple :=
  sort (q.map fun x => (x+d)%15)

def encode (q : Triple) : Nat :=
  q.foldl (fun acc x => 15*acc+x) 0

def canonical (q : Triple) : Triple :=
  points.foldl
    (fun prev d => let z := shift q d; if encode z < encode prev then z else prev) q

def distance15 (x y : Nat) : Nat :=
  let d := (x+15-y)%15
  min d (15-d)

def lengths : Triple → Tv
  | [x,y,z] => [distance15 x y, distance15 x z, distance15 y z]
  | _ => []

def threeDistinctGood (q : Triple) : Bool :=
  let ds := lengths q
  ds.length == 3 && (nub ds).length == 3 && !ds.contains 5

def allowedTriples : List Triple :=
  triples.filter (fun q => threeDistinctGood q && canonical q == q)

def compatible (q z : Triple) : Bool :=
  encode q < encode z && (lengths q).all (fun x => !(lengths z).contains x)

def systems : List Sys :=
  allowedTriples.flatMap (fun q => (allowedTriples.filter (compatible q)).map (fun z => (q,z)))

def fourSystems : List Sys :=
  [([0,1,4],[0,2,8]), ([0,1,4],[0,2,9]), ([0,1,12],[0,2,8]), ([0,1,12],[0,2,9])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem systemsExactly : systems = fourSystems := by decide

def liftMul (m : Nat) (A : Sys) : Sys :=
  let X := canonical (sort (A.1.map fun x => m*x%15))
  let Y := canonical (sort (A.2.map fun x => m*x%15))
  if encode X < encode Y then (X,Y) else (Y,X)

def mulIndex (m i : Nat) : Nat :=
  let tgt := liftMul m (fourSystems[i]?.getD ([],[]))
  ((List.range 4).find? (fun x => fourSystems[x]? == some tgt)).getD 4

theorem scalarOrbits :
  sort (nub (([1,2,4,7,8,11,13,14] : List Nat).map (fun m => mulIndex m 0))) = [0,3] ∧
  sort (nub (([1,2,4,7,8,11,13,14] : List Nat).map (fun m => mulIndex m 1))) = [1,2]
  := by decide

def gh (a b : Nat) : Nat := ((List.range 15).find? (fun x => x%5==a && x%3==b)).getD 0

def forms : List (Nat × Nat) := [(1,0),(0,1),(1,1),(1,2)]

def vdot (x y : Nat × Nat) : Nat :=
  (x.1*y.1+x.2*y.2)%3

def vectors : List (Nat × Nat) :=
  (List.range 3).flatMap (fun x => (List.range 3).map (fun y => (x,y)))

abbrev Matrix := (Nat × Nat) × (Nat × Nat)
def actMat (m : Matrix) (x : Nat × Nat) : Nat × Nat := (vdot m.1 x,vdot m.2 x)

def actionData (m : Matrix) (a : Nat) : List (Nat × Nat) :=
  forms.map fun v =>
    let vs := vectors.filter (fun x => vdot v x == 0)
    let j := ((List.range 4).find? fun j =>
      let w := forms[j]?.getD (0,0)
      vs.all fun x => vdot w (actMat m x) == 0).getD 4
    let w := forms[j]?.getD (0,0)
    let x := (vectors.find? fun x => vdot v x == 1).getD (0,0)
    (j, gh a (vdot w (actMat m x)))

def gens : List (List (Nat × Nat)) :=
  [actionData ((1,0),(0,1)) 2,
    actionData ((0,1),(1,0)) 1,
    actionData ((1,1),(0,1)) 1,
    actionData ((2,0),(0,1)) 1]

theorem getsGenerators :
    gens =
      [[(0,7),(1,7),(2,7),(3,7)],
       [(1,1),(0,1),(2,1),(3,11)],
       [(3,1),(1,1),(0,1),(2,1)],
       [(0,11),(1,1),(3,11),(2,11)]] := by decide


def ids4 : List Nat := [0,1,2,3]

def multTable : Nat → List Nat
  | 1 => [0,1,2,3]
  | 7 => [3,1,2,0]
  | 11 => [3,2,1,0]
  | _ => []

theorem tables :
    ([1,7,11] : List Nat).map (fun m => ids4.map (mulIndex m)) =
    ([1,7,11] : List Nat).map multTable := by decide

def map1 : List (List (Nat × Nat)) :=
    [[(0,7),(1,7),(2,7),(3,7)],
     [(1,1),(0,1),(2,1),(3,11)],
     [(3,1),(1,1),(0,1),(2,1)],
     [(0,11),(1,1),(3,11),(2,11)]]

def encode4 (xs : List Nat) : Nat :=
  xs.foldr (fun x a => x+4*a) 0

def move (m : List (Nat × Nat)) (x : Nat) : Nat :=
  (m.zip (ids4.map (fun i => (x/(4^i))%4))).foldl
    (fun s ((j,v),a) => s+(4^j)*((multTable v)[a]?.getD 4)) 0

def step (L : List Nat) : List Nat :=
  nub (L ++ (map1.flatMap (fun m => L.map (move m))))

def expand : Nat → List Nat → List Nat
  | 0,L => L
  | n+1,L => expand n (step L)

def seeds : List (List Nat) :=
  [[0,0,0,0],[0,0,0,1],[0,0,1,1],[0,0,3,1],[0,1,1,1],[0,1,1,2],[1,1,1,1]]

def orbs : List (List Nat) :=
  seeds.map (fun s => expand 6 [encode4 s])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem orbitSizes : orbs.map List.length = [16,48,96,16,48,16,16] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem orbitPartition :
    (sort orbs.flatten) = List.range 256 := by decide

def stays (L : List Nat) : Bool :=
  map1.all (fun m => L.all (fun x => L.contains (move m x)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem orbitClosed : orbs.all stays = true := by decide

theorem residualSizes :
    (8145060+2*105)/45-70 = 2154*84 ∧
    (8145060+8*105)/45-252 = 2152*84 := by decide

#print axioms systemsExactly
#print axioms scalarOrbits
#print axioms getsGenerators
#print axioms tables
#print axioms orbitSizes
#print axioms orbitPartition
#print axioms orbitClosed
#print axioms residualSizes
end Steiner45QuotientSkeleton
