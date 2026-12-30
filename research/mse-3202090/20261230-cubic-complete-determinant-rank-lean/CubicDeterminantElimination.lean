
namespace CubicDeterminantElimination

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws CubicDeterminantColumnLaws
  CubicDeterminantPivot CubicRankSelect
attribute [local instance] Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

def flipCols {n : Nat} (M : Fin n→Fin n→F) (a b : Fin n) : Fin n→Fin n→F :=
  fun i j=>M i (CubicDeterminantListLaws.flip a b j)

theorem flipCols_word_term {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n))
    (hx : xs∈enumPermLists n) (a b : Fin n) (ab : a≠b) :
    rowWordTerm (flipCols M a b) xs= -rowWordTerm M (xs.map (CubicDeterminantListLaws.flip a b)) := by
  rw [rowWordTerm,rowWordTerm,sign_word_flip_values xs hx a b ab,Ring.intCast_neg]
  have e : ((List.finRange n).map (fun i=>flipCols M a b i ((xs[i.val]?).getD i))) =
      ((List.finRange n).map (fun i=>M i (((xs.map (CubicDeterminantListLaws.flip a b))[i.val]?).getD i))) := by
    apply List.map_congr_left
    intro i im
    have h : i.val<xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    simp [flipCols,List.getElem?_map,List.getElem?_eq_getElem h]
  rw [e]
  grind only

theorem flipCols_det_neg {n : Nat} (M : Fin n→Fin n→F) (a b : Fin n) (ab : a≠b) :
    listDet (flipCols M a b)= -listDet M := by
  have ep := sum_perm (rowWordTerm M) (flipped_values_preserve_census a b)
  simp only [List.map_map,Function.comp_def] at ep
  have q : ((enumPermLists n).map (rowWordTerm (flipCols M a b))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M (xs.map (CubicDeterminantListLaws.flip a b)))) := by
    apply List.map_congr_left
    intro xs hx
    exact flipCols_word_term M xs hx a b ab
  unfold listDet
  rw [q,sum_negated_words,ep]

omit [Field F] in
theorem flipCols_equal {n : Nat} (M : Fin n→Fin n→F) (a : Fin n) :
    flipCols M a a=M := by
  funext i j
  unfold flipCols CubicDeterminantListLaws.flip
  by_cases h : j=a <;> simp [h]

theorem flipCols_independent {n : Nat} (M : Fin n→Fin n→F) (a b : Fin n)
    (hf : RowsIndependent M) : RowsIndependent (flipCols M a b) := by
  intro v e i
  apply hf v _ i
  intro j
  have z := e (CubicDeterminantListLaws.flip a b j)
  simpa only [combo,flipCols,flip_twice] using z

theorem replace_row_add {n : Nat} (M : Fin n→Fin n→F) (i : Fin n) (u v : Fin n→F) :
    listDet (replaceRow M i (fun j=>u j+v j)) =
      listDet (replaceRow M i u)+listDet (replaceRow M i v) := by
  unfold listDet
  rw [←sum_map_add]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  simp only [row_replace_factor]
  grind only

theorem replace_row_smul {n : Nat} (M : Fin n→Fin n→F) (i : Fin n) (u : Fin n→F) (c : F) :
    listDet (replaceRow M i (fun j=>c*u j))=c*listDet (replaceRow M i u) := by
  unfold listDet
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  simp only [row_replace_factor,Semiring.mul_assoc]

def rowEliminationSet {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (c : F)
    (t : Fin (n+1)→F) (s : List (Fin (n+1))) : Fin (n+1)→Fin (n+1)→F :=
  fun i j=>if i∈s then c*M i j-t i*M 0 j else M i j

theorem row_elimination_det {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (c : F)
    (t : Fin (n+1)→F) (s : List (Fin (n+1)))
    (hn : s.Nodup) (h0 : (0:Fin (n+1))∉s) (two : (2:F)≠0) :
    listDet (rowEliminationSet M c t s)=c^s.length*listDet M := by
  induction s with
  | nil =>
    have z : rowEliminationSet M c t []=M := by funext i j; simp [rowEliminationSet]
    rw [z,List.length_nil,Semiring.pow_zero,Semiring.one_mul]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    have no : (0:Fin (n+1))∉s := fun e=>h0 (List.mem_cons_of_mem i e)
    have ino : i≠0 := fun e=>h0 (by rw [e]; exact List.mem_cons_self)
    let E := rowEliminationSet M c t s
    have q : rowEliminationSet M c t (i::s) =
        replaceRow E i (fun j=>c*E i j+(-t i)*E 0 j) := by
      funext a b
      by_cases e : a=i
      · subst a
        simp [rowEliminationSet,replaceRow,E,hi,no]
        grind only
      · simp [rowEliminationSet,replaceRow,E,e]
    have id : replaceRow E i (E i)=E := by
      funext a b
      by_cases e : a=i
      · subst a; simp [replaceRow]
      · simp [replaceRow,e]
    have same : ∀ b,replaceRow E i (E 0) i b=replaceRow E i (E 0) 0 b := by
      intro b; simp [replaceRow,Ne.symm ino]
    rw [q,replace_row_add,replace_row_smul,replace_row_smul,id,
      canonical_det_equal_row_zero _ _ _ ino two same,Semiring.mul_zero,Semiring.add_zero]
    change c*listDet (rowEliminationSet M c t s)=_
    rw [ih hs no,List.length_cons,Semiring.pow_succ]
    grind only

def tailIndices (n : Nat) : List (Fin (n+1)) := (List.finRange n).map Fin.succ

theorem tail_indices_nodup (n : Nat) : (tailIndices n).Nodup := by
  unfold tailIndices
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp (fun h e=>h (Fin.succ_inj.mp e))

theorem zero_not_tail_indices (n : Nat) : (0:Fin (n+1))∉tailIndices n := by
  intro e
  obtain ⟨i,_,z⟩ := List.mem_map.mp e
  have w := congrArg Fin.val z
  simp at w

theorem tail_indices_mem_succ {n : Nat} (i : Fin n) : i.succ∈tailIndices n :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem eliminate_first_column_independent {n : Nat} (M : Fin (n+1)→Fin (n+1)→F)
    (ind : RowsIndependent M) (hn : M 0 0≠0) :
    let E := rowEliminationSet M (M 0 0) (fun i=>M i 0) (tailIndices n)
    RowsIndependent (tailMatrix E) := by
  let E := rowEliminationSet M (M 0 0) (fun i=>M i 0) (tailIndices n)
  have el := elim_rows_independent M ind 0 hn
  have et : (fun i j=>elimRows M 0 i j.succ)=tailMatrix E := by
    funext i j
    simp only [elimRows,tailMatrix,E,rowEliminationSet,tail_indices_mem_succ,if_true]
  change RowsIndependent (tailMatrix E)
  intro v ev i
  apply el v _ i
  intro j
  let k := j.val.pred j.property
  have g : combo (elimRows M 0) v k.succ=0 := by
    change combo (fun i j=>elimRows M 0 i j.succ) v k=0
    rw [et]
    exact ev k
  change combo (elimRows M 0) v j.val=0
  simpa only [k,Fin.succ_pred] using g

theorem determinant_nonzero_of_row_independent (n : Nat) (M : Fin n→Fin n→F)
    (two : (2:F)≠0) (ind : RowsIndependent M) : listDet M≠0 := by
  induction n with
  | zero =>
    have e : listDet M=(1:F) := by
      simp only [listDet,enumPermLists,List.finRange_zero,enumerate,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,rowWordTerm,wordSign,inversions,Int.pow_zero,
        Ring.intCast_one,List.prod_nil,Semiring.one_mul,Semiring.add_zero]
    rw [e]
    exact Ne.symm Field.zero_ne_one
  | succ n ih =>
    obtain ⟨p,hp⟩ := exists_pivot_nonzero M ind
    let P := flipCols M 0 p
    have iP : RowsIndependent P := flipCols_independent M 0 p ind
    have p0 : P 0 0=M 0 p := by simp [P,flipCols,CubicDeterminantListLaws.flip]
    have pq : P 0 0≠0 := p0 ▸ hp
    let E := rowEliminationSet P (P 0 0) (fun i=>P i 0) (tailIndices n)
    have e1 := row_elimination_det P (P 0 0) (fun i=>P i 0) (tailIndices n)
      (tail_indices_nodup n) (zero_not_tail_indices n) two
    change listDet E=(P 0 0)^((tailIndices n).length)*listDet P at e1
    have no : ∀ i : Fin (n+1), i≠0 → E i 0=0 := by
      intro i
      refine Fin.cases (fun ne=>False.elim (ne rfl)) (fun k _=>?_) i
      simp only [E,rowEliminationSet,tail_indices_mem_succ,if_true]
      grind only
    have de := det_first_column_pivot E no
    have top : E 0 0=P 0 0 := by simp [E,rowEliminationSet,zero_not_tail_indices]
    rw [top] at de
    have tn : listDet (tailMatrix E)≠0 := ih _ (eliminate_first_column_independent P iP pq)
    have hp' : listDet P≠0 := by
      intro z
      rw [z,Semiring.mul_zero,de] at e1
      exact tn ((Field.of_mul_eq_zero e1).resolve_left pq)
    intro zm
    apply hp'
    by_cases pz : p=0
    · subst p
      unfold P
      rw [flipCols_equal,zm]
    · unfold P
      rw [flipCols_det_neg _ _ _ (Ne.symm pz),zm]
      grind only

def leftWitness {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F) : Prop :=
  (∃ j,v j≠0) ∧ ∀ j,((List.finRange n).map (fun i=>v i*M i j)).sum=0

theorem iterative_fsum_is_list {n : Nat} (f : Fin n→F) :
    fsum n f=((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,ih]

theorem determinant_zero_has_left_null {n : Nat} (M : Fin n→Fin n→F)
    (two : (2:F)≠0) (h0 : listDet M=0) : ∃ v : Fin n→F,leftWitness M v := by
  apply Classical.byContradiction
  intro bad
  have ind : RowsIndependent M := by
    intro v h i
    apply Classical.byContradiction
    intro hi
    apply bad
    refine ⟨v,⟨i,hi⟩,?_⟩
    intro j
    simpa only [combo,iterative_fsum_is_list] using h j
  exact (determinant_nonzero_of_row_independent n M two ind) h0

#print axioms flipCols_word_term
#print axioms flipCols_det_neg
#print axioms flipCols_equal
#print axioms flipCols_independent
#print axioms replace_row_add
#print axioms replace_row_smul
#print axioms row_elimination_det
#print axioms tail_indices_nodup
#print axioms zero_not_tail_indices
#print axioms tail_indices_mem_succ
#print axioms eliminate_first_column_independent
#print axioms determinant_nonzero_of_row_independent
#print axioms iterative_fsum_is_list
#print axioms determinant_zero_has_left_null

end CubicDeterminantElimination
