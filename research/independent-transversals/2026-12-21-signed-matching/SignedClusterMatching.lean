import Std
namespace SignedClusterMatching
abbrev Cell := Nat × Nat × Nat
def fixture : List (List Cell) :=
  [[(0,19,1),(1,19,1)],[(0,19,1),(1,1,19)],[(1,9,10),(2,9,10)],
   [(2,19,1),(3,19,1)],[(2,19,1),(3,1,19)],[(3,10,10),(0,9,10)]]
def assignments : List (List Cell) → List (List Cell)
  | [] => [[]]
  | r :: rs => r.flatMap (fun c => (assignments rs).map (c :: ·))
def shoreWeight (A : List Cell) (j : Nat) : Nat :=
  let cs := A.filter (fun c => c.1 = j)
  if cs.isEmpty then 1 else (cs.map (fun c => c.2.1)).prod + (cs.map (fun c => c.2.2)).prod
def safeCount (A : List (List Cell)) : Nat :=
  ((assignments A).map fun a => ((List.range 4).map (shoreWeight a)).prod).sum
def occupied (A : List Cell) : Nat := (A.map (·.1)).eraseDups.length
def u (row : List Cell) (j : Nat) : Int :=
  let den := (row.map (fun c => c.2.1+c.2.2)).sum
  let s := ((row.filter (fun c => c.1 = j)).map
    (fun c : Cell => (c.2.1 : Int) - (c.2.2 : Int))).sum
  s * (Int.ofNat (29640 / den))
def wij (r s : List Cell) : Int :=
  ((List.range 4).map (fun j => u r j * u s j)).sum
def negSum (i : Nat) : Nat :=
  (((List.range 6).filter (· != i)).map fun k => (-wij fixture[i]! fixture[k]!).toNat).sum
theorem finite_count : safeCount fixture = 696528021 := by decide
theorem finite_cover : (assignments fixture).all (fun a => 2 ≤ occupied a) = true := by decide
theorem finite_negative :
    (List.range 6).all (fun i => negSum i * 760 ≤ 27 * 29640^2) = true ∧
    (List.range 6).any (fun i => negSum i * 760 = 27 * 29640^2) = true := by decide
theorem floor : 9 * 400 < 19 * 190 := by decide
theorem baseAboveOne : 20^4 < 2 * 19^4 := by decide
theorem baseSquared : 2 * 20^8 < (2 * 19^4)^2 := by decide
theorem geometricUpper : 16 * 19 < 20^2 := by decide
theorem targetMargin : 2 * 20^6 < safeCount fixture := by decide
#print axioms finite_count
#print axioms finite_cover
#print axioms finite_negative
#print axioms floor
#print axioms baseAboveOne
#print axioms baseSquared
#print axioms geometricUpper
#print axioms targetMargin
end SignedClusterMatching
