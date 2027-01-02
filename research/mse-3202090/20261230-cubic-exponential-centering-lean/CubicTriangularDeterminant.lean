
namespace CubicTriangularDeterminant

open Lean.Grind CubicDeterminantListLaws CubicDeterminantElimination CubicCompletePermutations

variable {F : Type} [Field F]

def sparseRowCombo {n : Nat} (M : Fin n→Fin n→F) (ts : List (Fin n×F)) (j : Fin n) : F :=
  (ts.map (fun t=>t.2*M t.1 j)).sum

theorem determinant_replace_sparse_row {n : Nat} (M : Fin n→Fin n→F) (i : Fin n)
    (ts : List (Fin n×F)) :
    listDet (replaceRow M i (sparseRowCombo M ts)) =
      (ts.map (fun t=>t.2*listDet (replaceRow M i (M t.1)))).sum := by
  unfold listDet
  have e : ((enumPermLists n).map (rowWordTerm (replaceRow M i (sparseRowCombo M ts)))).sum =
      ((enumPermLists n).map (fun xs=>(ts.map (fun t=>
        (t.2*M t.1 ((xs[i.val]?).getD i))*rowResidual M i xs)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro xs _
    rw [row_replace_factor]
    exact (sum_map_mul_right _ _ _).symm
  rw [e,sum_exchange]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro t ht
  rw [←sum_map_mul_left]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro xs hx
  rw [row_replace_factor]
  grind only

theorem determinant_add_sparse_others {n : Nat} (M : Fin n→Fin n→F) (i : Fin n)
    (ts : List (Fin n×F)) (h2 : (2:F)≠0) (h : ∀ p∈ts,p.1≠i) :
    listDet (replaceRow M i (fun j=>M i j+sparseRowCombo M ts j))=listDet M := by
  rw [replace_row_add,determinant_replace_sparse_row]
  have sm : (ts.map (fun t=>t.2*listDet (replaceRow M i (M t.1)))).sum=0 := by
    apply sum_map_all_zero
    intro p hp
    have ep : ∀ j, replaceRow M i (M p.1) i j=replaceRow M i (M p.1) p.1 j := by
      intro j
      simp [replaceRow,h p hp]
    rw [canonical_det_equal_row_zero _ _ _ (Ne.symm (h p hp)) h2 ep,Semiring.mul_zero]
  have ident : replaceRow M i (M i)=M := by
    funext j k
    by_cases e : j=i
    · subst j; simp [replaceRow]
    · simp [replaceRow,e]
  rw [sm,ident,Semiring.add_zero]

def mixRows {n : Nat} (A B : Fin n→Fin n→F) (k : Nat) : Fin n→Fin n→F :=
  fun i j=>if i.val<k then A i j else B i j

/-- Unit lower-triangular replacement uses exactly the earlier old rows.
    The proof changes rows from the greatest index to the least. -/
theorem determinant_unit_triangular {n : Nat} (A B : Fin n→Fin n→F)
    (h2 : (2:F)≠0)
    (h : ∀ i,∃ ts : List (Fin n×F),(∀ t∈ts,t.1.val<i.val) ∧
      ∀ j,B i j=A i j+sparseRowCombo A ts j) :
    listDet B=listDet A := by
  have proc (k : Nat) (hk : k≤n) : listDet (mixRows A B k)=listDet B := by
    induction k with
    | zero =>
      have e : mixRows A B 0=B := by funext i j; simp [mixRows]
      rw [e]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      let M := mixRows A B (k+1)
      obtain ⟨ts,orig,eq⟩ := h i
      have im : ∀ j,M i j=A i j := by
        intro j
        simp [M,mixRows,i]
      have prev : ∀ p∈ts,∀ j,M p.1 j=A p.1 j := by
        intro p pp j
        have z := orig p pp
        change p.1.val<k at z
        have z' : p.1.val<k+1 := by omega
        simp [M,mixRows,z']
      have c : ∀ j,sparseRowCombo A ts j=sparseRowCombo M ts j := by
        intro j
        unfold sparseRowCombo
        apply congrArg (fun p : List F=>p.sum)
        apply List.map_congr_left
        intro p pp
        rw [prev p pp]
      have r : (B i : Fin n→F)=fun j=>M i j+sparseRowCombo M ts j := by
        funext j
        rw [eq,im,c]
      have u : mixRows A B k=replaceRow M i (B i) := by
        funext j t
        by_cases g : j=i
        · subst j
          simp [mixRows,replaceRow,i]
        · have z : j.val≠k := fun q=>g (Fin.ext q)
          have zz : j.val<k+1 ↔ j.val<k := by omega
          simp [M,mixRows,replaceRow,g,zz]
      have det := determinant_add_sparse_others M i ts h2
        (fun p pp e=>Nat.ne_of_lt (orig p pp) (congrArg Fin.val e))
      have rev : listDet (mixRows A B k)=listDet M := by
        rw [u,r,det]
      exact rev.symm.trans (ih (by omega))
  have e : mixRows A B n=A := by
    funext i j
    simp [mixRows,i.isLt]
  have z := proc n (Nat.le_refl _)
  rwa [e,eq_comm] at z

#print axioms determinant_replace_sparse_row
#print axioms determinant_add_sparse_others
#print axioms determinant_unit_triangular

end CubicTriangularDeterminant
