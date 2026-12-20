namespace TransportFixtures
def labels : List Nat := [0,1,2,3,4,5]
def elt (A : List (List Nat)) (i j : Nat) : Nat := (A[i]?.getD [])[j]?.getD 0
def triples : List (List Nat) :=
  labels.flatMap fun x => labels.flatMap fun y => labels.map fun z => [x,y,z]
def count (A B : List (List Nat)) (signed clipped : Bool) : Int :=
  (triples.map fun q =>
    let w := (List.zip [0,1,2] q).map (fun (i,j) => (elt B i j : Int))
    let removed := if signed then q else q.eraseDups
    w.prod * ([0,1,2].map fun i =>
      let left := Int.ofNat ((A[i]?.getD []).sum) -
        ((removed.map fun j => (elt A i j : Int))).sum
      if clipped then max 0 left else left).prod).sum
def L := [[0,4,0,1,5,0],[0,0,1,4,0,5],[5,1,4,0,0,0]]
def R := [[1,5,0,0,0,4],[4,0,0,5,1,0],[0,0,5,0,4,1]]
def dense := [[9,9,0,1,1,0],[1,0,9,9,0,1],[0,1,1,0,9,9]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks :
  count L R false false = 65000 ∧ count R L false false = 65000 ∧
  count L R true false = 23000 ∧ count R L true false = 23000 ∧
  count L R true true = 44600 ∧ count R L true true = 44600 ∧
  count dense dense false false = 8357696 := by decide
#print axioms checks
end TransportFixtures
