import Lean

/-! At the 305/127 specialization a concrete pair of five-element sets
has exactly 24 square sums. This is not a solution of MSE 3099983. -/

namespace WiderSquareGridNear305

def A : Array Nat := #[0, 70221547596375, 218508790732375, 2492797287180375, 2822376761601111]
def B : Array Nat := #[12753790850025, 50520749762025, 81502707573225, 3346085095076025, 4230529017695289]

def roots : Array (Array (Option Nat)) := #[
  #[some 3571245, some 7107795, some 9027885, some 57845355, some 65042517],
  #[some 9109080, some 10988280, some 12317640, some 58449180, some 65580108],
  #[some 15207320, some 16402120, some 17320840, some 59704220, some 66701108],
  #[some 50055480, some 50431320, some 50737560, some 76412580, some 81995892],
  #[some 53245944, none, some 53887656, some 78539556, some 83981580]
]

def rootAt (i j : Nat) := (roots[i]!)[j]!
def sumAt (i j : Nat) := A[i]! + B[j]!
def hasRoot (i j : Nat) : Bool := (rootAt i j).isSome

def checkCell (i j : Nat) : Bool :=
  match rootAt i j with
  | some r => decide (r*r = sumAt i j)
  | none => (i == 4) && (j == 1)

theorem ordered_rows : A.toList.Pairwise (fun a b => a<b) := by decide
theorem ordered_cols : B.toList.Pairwise (fun a b => a<b) := by decide
theorem dimensions : A.size=5 ∧ B.size=5 ∧ roots.size=5 ∧
    (roots.toList.all fun r => r.size == 5) = true := by decide

theorem all_explicit_checks :
    ((List.range 5).all fun i => (List.range 5).all (checkCell i)) = true := by decide

theorem exact_twentyfour_witnesses :
    ((List.range 5).map fun i =>
      ((List.range 5).filter (hasRoot i)).length).foldl Nat.add 0 = 24 := by decide

theorem certified_cell (i j : Nat) (hi : i<5) (hj : j<5)
    (r : Nat) (hr : rootAt i j = some r) : r*r = sumAt i j := by
  have h0 := (List.all_eq_true.mp all_explicit_checks) i (List.mem_range.mpr hi)
  have h1 := (List.all_eq_true.mp h0) j (List.mem_range.mpr hj)
  apply of_decide_eq_true
  simpa only [checkCell,hr] using h1

theorem missing_value : sumAt 4 1 = 2872897511363136 := by decide

private theorem not_five_residue (r : Nat) (h : r<7) : r*r%7 ≠ 5 := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases H with h|h|h|h|h|h|h <;> subst r <;> decide

theorem missing_is_not_square :
    ¬ ∃ r : Nat, r*r = sumAt 4 1 := by
  rintro ⟨r,hr⟩
  have hm : (r%7)*(r%7)%7 = 5 := by
    rw [← Nat.mul_mod,hr,missing_value]
  exact not_five_residue (r%7) (Nat.mod_lt _ (by decide)) hm

#print axioms ordered_rows
#print axioms ordered_cols
#print axioms dimensions
#print axioms all_explicit_checks
#print axioms exact_twentyfour_witnesses
#print axioms certified_cell
#print axioms missing_value
#print axioms missing_is_not_square

end WiderSquareGridNear305
