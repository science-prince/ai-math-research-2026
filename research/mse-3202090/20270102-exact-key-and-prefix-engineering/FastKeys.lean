import LiveSparseKeys

namespace CubicFastKeys
open CubicFiniteSparseKeys

/-- The same ascending set-bit enumeration, with a carried absolute offset
and a tail argument instead of repeatedly mapping and appending lists. -/
def positionsAcc : Nat → Nat → Nat → List Nat → List Nat
  | 0, a, w, acc => if w.testBit 0 then a :: acc else acc
  | d+1, a, w, acc => if w = 0 then acc else
      let k := 2 ^ d
      positionsAcc d a (w &&& (2 ^ k - 1)) (positionsAcc d (a+k) (w >>> k) acc)

theorem positionsAcc_eq (d a w : Nat) (acc : List Nat) :
    positionsAcc d a w acc = (positions d w).map (a+·) ++ acc := by
  induction d generalizing a w acc with
  | zero =>
    by_cases h : w.testBit 0 = true <;> simp [positionsAcc,positions,h]
  | succ d ih =>
    by_cases h : w = 0
    · simp [positionsAcc,positions,h]
    · simp [positionsAcc,positions,h,ih,List.map_append,List.map_map,Function.comp_def,
        Nat.add_assoc,List.append_assoc]

def positionsFast (d w : Nat) : List Nat := positionsAcc d 0 w []

theorem positionsFast_eq (d w : Nat) : positionsFast d w=positions d w := by
  simp [positionsFast,positionsAcc_eq]

theorem mem_positionsFast (d w i : Nat) :
    i∈positionsFast d w ↔ i<2^d∧w.testBit i=true := by
  rw [positionsFast_eq,mem_positions]

#print axioms positionsFast_eq
#print axioms mem_positionsFast
end CubicFastKeys
