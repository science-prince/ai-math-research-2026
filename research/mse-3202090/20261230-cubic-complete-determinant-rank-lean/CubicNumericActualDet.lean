
namespace CubicNumericActualDet

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws CubicDeterminantColumnLaws
attribute [local instance] Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

noncomputable def completeChoices (F : Type) [Field F] (n : Nat) :
    List (CubicSyntheticRoots.SignedChoice F n) :=
  (completePerms n).map CubicCanonicalNorm.castSignedChoice

theorem valid_word_term_eq {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n))
    (h : xs∈enumPermLists n) :
    ((listPermutation xs h).sign:F)*
      ((List.finRange n).map (fun i=>M i ((listPermutation xs h).fn i))).prod =
      rowWordTerm M xs := by
  unfold rowWordTerm
  have id : ((List.finRange n).map (fun i=>M i ((listPermutation xs h).fn i))) =
      ((List.finRange n).map (fun i=>M i (xs[i.val]?.getD i))) := by
    apply List.map_congr_left
    intro i im
    have il : i.val<xs.length := by rw [enum_perm_len xs h]; exact i.isLt
    rw [List.getElem?_eq_getElem il,Option.getD_some]
    rfl
  rw [id]
  rfl

theorem complete_numeric_det_eq {n : Nat} (M : Fin n→Fin n→F) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=listDet M := by
  unfold CubicSyntheticRoots.numericDet completeChoices completePerms listDet
  simp only [List.map_map,Function.comp_def,CubicCanonicalNorm.column_choice_equals_row_choice]
  apply congrArg (fun xs : List F=>xs.sum)
  have e : ((enumPermLists n).attach.map (fun x =>
      ((listPermutation x.val x.property).sign:F)*
      ((List.finRange n).map (fun i=>M i ((listPermutation x.val x.property).fn i))).prod)) =
      ((enumPermLists n).attach.map (fun x=>rowWordTerm M x.val)) := by
    apply List.map_congr_left
    intro xs hx
    exact valid_word_term_eq M xs.val xs.property
  rw [e]
  have h := congrArg (List.map (rowWordTerm M)) (List.attach_map_subtype_val (enumPermLists n))
  simpa only [List.map_map,Function.comp_def] using h

theorem complete_numeric_det_equal_rows {n : Nat} (M : Fin n→Fin n→F) (i j : Fin n)
    (ij : i≠j) (two : (2:F)≠0) (h : ∀ k,M i k=M j k) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_equal_row_zero M i j ij two h

theorem complete_numeric_det_equal_columns {n : Nat} (M : Fin n→Fin n→F) (i j : Fin n)
    (ij : i≠j) (two : (2:F)≠0) (h : ∀ k,M k i=M k j) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_equal_columns_zero M i j ij two h

theorem complete_numeric_det_row_scaled_zero {n : Nat} (v : Fin n→F) (M : Fin n→Fin n→F)
    (h : CubicSyntheticRoots.numericDet M (completeChoices F n)=0) :
    CubicSyntheticRoots.numericDet (fun i j=>v i*M i j) (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq] at h ⊢
  exact canonical_det_scaled_zero v M h

theorem complete_numeric_det_right_null {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F)
    (two : (2:F)≠0) (nv : ∃ i,v i≠0)
    (h : ∀ i,((List.finRange n).map (fun j=>M i j*v j)).sum=0) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  apply canonical_det_right_null_zero M v two nv
  intro i
  simpa only [finiteWeightedCols,CommSemiring.mul_comm] using h i

theorem complete_numeric_det_left_relation_zero {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F)
    (two : (2:F)≠0) (nv : ∃ i,v i≠0)
    (h : ∀ j,((List.finRange n).map (fun i=>v i*M i j)).sum=0) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_left_null_zero M v two nv h

#print axioms valid_word_term_eq
#print axioms complete_numeric_det_eq
#print axioms complete_numeric_det_equal_rows
#print axioms complete_numeric_det_equal_columns
#print axioms complete_numeric_det_row_scaled_zero
#print axioms complete_numeric_det_right_null
#print axioms complete_numeric_det_left_relation_zero

end CubicNumericActualDet
