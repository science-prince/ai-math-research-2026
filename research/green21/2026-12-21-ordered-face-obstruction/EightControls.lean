import Std

namespace Green21OrderedPullback

-- Increasing t-tuples selected from xs.
def chooseOrdered : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (chooseOrdered r xs).map (x :: ·) ++ chooseOrdered (r + 1) xs

def n8keys := chooseOrdered 4 (List.range 8)
def n8witness : List Nat := [22, 77, 50, 65, 72, 3, 55, 59, 5, 18, 65, 50, 3, 3, 67, 66, 64, 76, 45, 56, 39, 73, 38, 38, 57, 55, 9, 30, 8, 8, 2, 30, 40, 70, 43, 66, 64, 76, 72, 56, 39, 73, 38, 38, 57, 51, 34, 68, 33, 33, 63, 70, 70, 57, 40, 23, 51, 74, 50, 50, 16, 58, 58, 53, 54, 48, 48, 76, 77, 22]

def val (x : List Nat) := n8witness[n8keys.idxOf x]!

def goodRow : List Nat → Bool
  | [i,j,k,l,m] => (val [i,j,k,l] + val [j,k,l,m] + 76 * val [i,j,l,m]) % 79 == 0
  | _ => false

set_option maxRecDepth 4096 in
theorem inputGates :
    ((List.range 77).map (·+2)).all (fun i => 79 % i != 0) = true ∧
    ([1,1,76,2,77,77,78] : List Nat).all (· != 0) = true ∧
    ((List.range 78).map (fun i => 2 * (i+1) + (76*(i+1)) % 79)).foldl min 79 = 53 := by decide

theorem rowTable :
    n8keys.length = 70 ∧ n8witness.length = n8keys.length ∧
    n8witness.all (fun x => 0 < x && x < 79) = true ∧
    (chooseOrdered 5 (List.range 8)).length = 56 ∧
    (chooseOrdered 5 (List.range 8)).all goodRow = true := by decide

end Green21OrderedPullback
#print axioms Green21OrderedPullback.inputGates
#print axioms Green21OrderedPullback.rowTable
