import Lean

/-! A complete 4×6 square-additive core and two 24-of-25 siblings.
These explicit data do not solve the general 5×5 conjecture. -/

namespace WiderSquareGridNear305Siblings

def A : Array Nat := #[0, 70221547596375, 218508790732375, 2492797287180375, 2822376761601111]
def B : Array Nat := #[12753790850025, 50520749762025, 81502707573225, 327520049175225, 3346085095076025, 4230529017695289]
def roots : Array (Array (Option Nat)) := #[
  #[some 3571245, some 7107795, some 9027885, some 18097515, some 57845355, some 65042517],
  #[some 9109080, some 10988280, some 12317640, some 19943460, some 58449180, some 65580108],
  #[some 15207320, some 16402120, some 17320840, some 23367260, some 59704220, some 66701108],
  #[some 50055480, some 50431320, some 50737560, some 53106660, some 76412580, some 81995892],
  #[some 53245944, none, some 53887656, none, some 78539556, some 83981580]
]

def rootAt (i j : Nat) := (roots[i]!)[j]!
def sumAt (i j : Nat) := A[i]! + B[j]!
def hasRoot (i j : Nat) : Bool := (rootAt i j).isSome

def checkCell (i j : Nat) : Bool :=
  match rootAt i j with
  | some r => decide (r*r = sumAt i j)
  | none => (i == 4) && ((j == 1) || (j == 3))

theorem ordered_rows : A.toList.Pairwise (fun a b => a<b) := by decide
theorem ordered_cols : B.toList.Pairwise (fun a b => a<b) := by decide
theorem dimensions : A.size=5 ∧ B.size=6 ∧ roots.size=5 ∧
    (roots.toList.all fun r => r.size == 6) = true := by decide

theorem labels_match_all_certificates :
    ((List.range 5).all fun i => (List.range 6).all (checkCell i)) = true := by decide

theorem core_data_has_all_24 :
    ((List.range 4).all fun i => (List.range 6).all (hasRoot i)) = true := by decide

theorem certified_cell (i j : Nat) (hi : i<5) (hj : j<6)
    (r : Nat) (hr : rootAt i j = some r) : r*r = sumAt i j := by
  have h0 := (List.all_eq_true.mp labels_match_all_certificates) i (List.mem_range.mpr hi)
  have h1 := (List.all_eq_true.mp h0) j (List.mem_range.mpr hj)
  apply of_decide_eq_true
  simpa only [checkCell,hr] using h1

theorem core_all_square (i j : Nat) (hi : i<4) (hj : j<6) :
    ∃ r : Nat, r*r = sumAt i j := by
  have h0 := (List.all_eq_true.mp core_data_has_all_24) i (List.mem_range.mpr hi)
  have h1 := (List.all_eq_true.mp h0) j (List.mem_range.mpr hj)
  rcases hr : rootAt i j with _|r
  · simp [hasRoot,hr] at h1
  · exact ⟨r,certified_cell i j (by omega) hj r hr⟩

def countExcept (omittedColumn : Nat) : Nat :=
  ((List.range 5).map fun i => ((List.range 6).filter (fun j =>
    (j != omittedColumn) && hasRoot i j)).length).foldl Nat.add 0

theorem both_siblings_have_24 :
    countExcept 1 = 24 ∧ countExcept 3 = 24 := by decide

theorem first_nonsquare_value : sumAt 4 1 = 2872897511363136 := by decide
theorem second_nonsquare_value : sumAt 4 3 = 3149896810776336 := by decide

private theorem not_five_residue (r : Nat) (h : r<7) : r*r%7 ≠ 5 := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases H with h|h|h|h|h|h|h <;> subst r <;> decide

private theorem residue5_no_square (n : Nat) (h : n%7 = 5) :
    ¬ ∃ r : Nat, r*r = n := by
  rintro ⟨r,hr⟩
  have hm : (r%7)*(r%7)%7 = 5 := by
    rw [← Nat.mul_mod,hr,h]
  exact not_five_residue (r%7) (Nat.mod_lt _ (by decide)) hm

theorem each_sibling_missing_cell_is_nonsquare :
    (¬ ∃ r : Nat, r*r = sumAt 4 1) ∧ (¬ ∃ r : Nat, r*r = sumAt 4 3) :=
  ⟨residue5_no_square _ (by decide),residue5_no_square _ (by decide)⟩

#print axioms ordered_rows
#print axioms ordered_cols
#print axioms dimensions
#print axioms labels_match_all_certificates
#print axioms core_data_has_all_24
#print axioms certified_cell
#print axioms core_all_square
#print axioms both_siblings_have_24
#print axioms first_nonsquare_value
#print axioms second_nonsquare_value
#print axioms each_sibling_missing_cell_is_nonsquare

end WiderSquareGridNear305Siblings
