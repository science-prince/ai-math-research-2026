import Std
namespace ComponentCapacity
theorem log2_lower_rational : 69 * 1215 < 100 * 842 := by decide
theorem log2_upper_rational : 25 * 10 < 36 * 7 := by decide
theorem log5_lower_rational : 8 * 76545 < 5 * 122492 := by decide
theorem log3_lower_rational : 1097 * 6720 < 1000 * 7379 := by decide
theorem log2_stronger_rational : 693 * 1215 < 1000 * 842 := by decide
theorem three_part_power : 15^33 < 2^8 * 5^3 * 11^33 := by decide
theorem five_part_power : 6^25 < 96 * 5^25 := by decide
theorem mixed_profile_gap : 2 * 8192 < 19683 := by decide

def drawCount : List (List Nat) → List Nat → Nat
  | [], _ => 1
  | row :: rest, used => (row.map fun phase => if phase ∈ used then 0 else drawCount rest (phase :: used)).sum

def rowsOf (parts : Nat) (columns : List (List Nat)) : List (List Nat) :=
  (List.range parts).map fun i => columns.zipIdx.flatMap fun (column, k) =>
    (column.filter fun j => j == i).map fun _ => k

def regular (parts degree : Nat) (columns : List (List Nat)) : Bool :=
  (rowsOf parts columns).all (fun row => row.length == 2 * degree) &&
    columns.all (fun col => col.all (fun i => (col.filter fun j => j != i).length == degree))

def completeQuotient (parts : Nat) (columns : List (List Nat)) : Bool :=
  (List.range parts).all fun i => (List.range parts).all fun j =>
    i == j || columns.any (fun col => col.contains i && col.contains j)

def triangleColumns : List (List Nat) :=
  [[0,1,3], [1,2,4], [2,3,5], [3,4,0], [4,5,1], [5,0,2], [0,2,4], [1,3,5]]
def mixedColumns : List (List Nat) :=
  [[0,0,1,1], [2,2,3,3], [4,4,5,5], [0,2,4], [0,3,5], [1,2,5], [1,3,4]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem triangle_fixture : regular 6 2 triangleColumns = true ∧ completeQuotient 6 triangleColumns = true ∧
  drawCount (rowsOf 6 triangleColumns) [] = 452 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem mixed_fixture : regular 6 2 mixedColumns = true ∧ completeQuotient 6 mixedColumns = true ∧
  drawCount (rowsOf 6 mixedColumns) [] = 288 := by decide
#print axioms log2_lower_rational
#print axioms three_part_power
#print axioms five_part_power
#print axioms triangle_fixture
#print axioms mixed_fixture
end ComponentCapacity
