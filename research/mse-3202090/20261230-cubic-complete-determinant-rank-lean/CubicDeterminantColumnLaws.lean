
namespace CubicDeterminantColumnLaws

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws
attribute [local instance] Lean.Grind.Ring.intCast

theorem swap_word_comm {n : Nat} (w : List (Fin n)) (i j : Nat)
    (hi : i<w.length) (hj : j<w.length) (hne : i≠j) : swapWord i j w=swapWord j i w := by
  rw [swapWord,swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  exact List.set_comm _ _ hne

theorem sign_word_flip_values {n : Nat} (xs : List (Fin n)) (hx : xs∈enumPermLists n)
    (i j : Fin n) (hne : i≠j) :
    wordSign (xs.map (CubicDeterminantListLaws.flip i j))= -wordSign xs := by
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  have nd := pm.symm.nodup (List.nodup_finRange n)
  obtain ⟨a,al,ea⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange i))
  obtain ⟨b,bl,eb⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
  have ne : a≠b := by
    intro z
    subst b
    exact hne (ea.symm.trans eb)
  have ea' : xs[a]?=some i := by rw [List.getElem?_eq_getElem al,ea]
  have eb' : xs[b]?=some j := by rw [List.getElem?_eq_getElem bl,eb]
  have e : xs.map (CubicDeterminantListLaws.flip i j)=swapWord a b xs := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map,swap_at_lookup xs a b k al bl ne]
    by_cases hka : k=a
    · subst k
      simp [swapIndex,ea',eb',CubicDeterminantListLaws.flip]
    · by_cases hkb : k=b
      · subst k
        simp [swapIndex,ea',eb',CubicDeterminantListLaws.flip,hka,Ne.symm hne]
      · simp only [swapIndex,if_neg hka,if_neg hkb]
        cases z : xs[k]? with
        | none => rfl
        | some c =>
          have c1 : c≠i := by
            intro h
            subst c
            have w := (List.getElem?_inj al nd).mp (ea'.trans z.symm)
            exact hka w.symm
          have c2 : c≠j := by
            intro h
            subst c
            have w := (List.getElem?_inj bl nd).mp (eb'.trans z.symm)
            exact hkb w.symm
          simp [CubicDeterminantListLaws.flip,c1,c2]
  rw [e]
  rcases Nat.lt_or_gt_of_ne ne with s|s
  · exact sign_swap_of_increasing_indices xs a b al bl s nd
  · rw [swap_word_comm xs a b al bl ne]
    exact sign_swap_of_increasing_indices xs b a bl al s nd

theorem flipped_values_preserve_census {n : Nat} (i j : Fin n) :
    ((enumPermLists n).map (fun xs=>xs.map (CubicDeterminantListLaws.flip i j))).Perm (enumPermLists n) := by
  have fi : Function.Injective (CubicDeterminantListLaws.flip i j) := by
    intro a b e
    have z := congrArg (CubicDeterminantListLaws.flip i j) e
    simpa only [flip_twice] using z
  have fs : Function.Surjective (CubicDeterminantListLaws.flip i j) := fun a=>⟨CubicDeterminantListLaws.flip i j a,flip_twice _ _ _⟩
  have mw : ∀ xs∈enumPermLists n,xs.map (CubicDeterminantListLaws.flip i j)∈enumPermLists n := by
    intro xs hx
    apply (enum_mem_perm _ _).mpr
    have e := ((enum_mem_perm (List.finRange n) xs).mp hx).map (CubicDeterminantListLaws.flip i j)
    exact e.trans (CubicPermutationWindow.finRange_perm ⟨CubicDeterminantListLaws.flip i j,fi,fs,1⟩)
  have rt (xs : List (Fin n)) : (xs.map (CubicDeterminantListLaws.flip i j)).map (CubicDeterminantListLaws.flip i j)=xs := by
    simp only [List.map_map,Function.comp_def,flip_twice]
    exact List.map_id xs
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  have nd' : ((enumPermLists n).map (fun xs=>xs.map (CubicDeterminantListLaws.flip i j))).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp nd).imp (fun no e=>no (by
      have z := congrArg (fun y=>y.map (CubicDeterminantListLaws.flip i j)) e
      simpa only [rt] using z))
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hp
    exact mw xs hx
  · intro hp
    exact List.mem_map.mpr ⟨p.map (CubicDeterminantListLaws.flip i j),mw p hp,rt p⟩

section Algebra

variable {F : Type} [Field F]

theorem column_word_term_neg {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n))
    (i j : Fin n) (hx : xs∈enumPermLists n) (hne : i≠j) (eq : ∀ k,M k i=M k j) :
    rowWordTerm M (xs.map (CubicDeterminantListLaws.flip i j))= -rowWordTerm M xs := by
  rw [rowWordTerm,rowWordTerm,sign_word_flip_values xs hx i j hne,Ring.intCast_neg]
  have z : ((List.finRange n).map (fun k=>M k (((xs.map (CubicDeterminantListLaws.flip i j))[k.val]?).getD k))).prod =
      ((List.finRange n).map (fun k=>M k ((xs[k.val]?).getD k))).prod := by
    apply congrArg (fun l : List F=>l.prod)
    apply List.map_congr_left
    intro k hk
    have w : k.val<xs.length := by rw [enum_perm_len xs hx]; exact k.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem w,Option.map_some,Option.getD_some]
    let c := xs[k.val]
    change M k (CubicDeterminantListLaws.flip i j c)=M k c
    by_cases ci : c=i
    · rw [ci]
      simpa [CubicDeterminantListLaws.flip] using (eq k).symm
    · by_cases cj : c=j
      · rw [cj]
        simpa [CubicDeterminantListLaws.flip,Ne.symm hne] using eq k
      · simp [CubicDeterminantListLaws.flip,ci,cj]
  rw [z,Ring.neg_mul]

theorem canonical_det_equal_columns_zero {n : Nat} (M : Fin n→Fin n→F) (i j : Fin n)
    (hne : i≠j) (h2 : (2:F)≠0) (eq : ∀ k,M k i=M k j) :
    listDet M=0 := by
  have ep := sum_perm (rowWordTerm M) (flipped_values_preserve_census i j)
  simp only [List.map_map,Function.comp_def] at ep
  have mp : ((enumPermLists n).map (fun xs=>rowWordTerm M (xs.map (CubicDeterminantListLaws.flip i j)))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M xs)) := by
    apply List.map_congr_left
    intro xs hx
    exact column_word_term_neg M xs i j hx hne eq
  rw [mp,sum_negated_words] at ep
  change -(listDet M)=listDet M at ep
  have z : 2*listDet M=0 := by grind only
  exact (Field.of_mul_eq_zero z).resolve_left h2

def replaceCol {n : Nat} (M : Fin n→Fin n→F) (j : Fin n) (v : Fin n→F) :
    Fin n→Fin n→F := fun i k=>if k=j then v i else M i k

def finiteWeightedCols {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F) :
    Fin n→F := fun i=>((List.finRange n).map (fun k=>v k*M i k)).sum

theorem column_replace_factor {n : Nat} (M : Fin n→Fin n→F) (j i : Fin n) (v : Fin n→F)
    (xs : List (Fin n)) (hx : xs∈enumPermLists n) (h : xs[i.val]?=some j) :
    rowWordTerm (replaceCol M j v) xs=v i*rowResidual M i xs := by
  let f := fun k=>replaceCol M j v k ((xs[k.val]?).getD k)
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  have nd := pm.symm.nodup (List.nodup_finRange n)
  have e := product_perm f ((List.perm_cons_erase (List.mem_finRange i)).symm)
  have h0 : f i=v i := by simp [f,replaceCol,h]
  have h1 : (((List.finRange n).erase i).map f)=
      (((List.finRange n).erase i).map (fun k=>M k ((xs[k.val]?).getD k))) := by
    apply List.map_congr_left
    intro k hk
    have ne := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have w : k.val<xs.length := by rw [enum_perm_len xs hx]; exact k.isLt
    have vi : i.val<xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    have xne : ((xs[k.val]?).getD k)≠j := by
      intro z
      have e0 : xs[k.val]?=some j := by
        rw [List.getElem?_eq_getElem w] at z ⊢
        exact congrArg some z
      have e1 := (List.getElem?_inj vi nd).mp (h.trans e0.symm)
      exact ne (Fin.ext e1.symm)
    simp [f,replaceCol,xne]
  simp only [List.map_cons,List.prod_cons,h0,h1] at e
  unfold rowWordTerm rowResidual
  change (wordSign xs:F)*((List.finRange n).map f).prod=_
  rw [←e]
  grind only

theorem col_replace_term_linear {n : Nat} (M : Fin n→Fin n→F) (j : Fin n) (v : Fin n→F)
    (xs : List (Fin n)) (hx : xs∈enumPermLists n) :
    rowWordTerm (replaceCol M j (finiteWeightedCols M v)) xs =
      ((List.finRange n).map (fun k=>v k*rowWordTerm (replaceCol M j (fun i=>M i k)) xs)).sum := by
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  obtain ⟨i,ii,eq⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
  let k : Fin n := ⟨i,by rw [enum_perm_len xs hx] at ii; exact ii⟩
  have ki : xs[k.val]?=some j := by
    change xs[i]?=some j
    rw [List.getElem?_eq_getElem ii,eq]
  rw [column_replace_factor M j k _ xs hx ki]
  change ((List.finRange n).map (fun j=>v j*M k j)).sum*rowResidual M k xs=_
  rw [←sum_map_mul_right]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro a ha
  rw [column_replace_factor M j k _ xs hx ki]
  grind only

theorem determinant_replace_column_linear {n : Nat} (M : Fin n→Fin n→F) (j : Fin n) (v : Fin n→F) :
    listDet (replaceCol M j (finiteWeightedCols M v)) =
      ((List.finRange n).map (fun k=>v k*listDet (replaceCol M j (fun i=>M i k)))).sum := by
  unfold listDet
  have z := List.map_congr_left
    (l:=enumPermLists n) (fun xs hx=>col_replace_term_linear M j v xs hx)
  rw [z,sum_exchange]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro a _
  exact sum_map_mul_left _ _ _

theorem canonical_det_right_null_zero {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F)
    (h2 : (2:F)≠0) (nv : ∃ i,v i≠0) (null : ∀ j,finiteWeightedCols M v j=0) :
    listDet M=0 := by
  obtain ⟨j,nj⟩ := nv
  have zeroLeft : listDet (replaceCol M j (finiteWeightedCols M v))=0 := by
    unfold listDet
    apply sum_map_all_zero
    intro xs hx
    have pm := (enum_mem_perm (List.finRange n) xs).mp hx
    obtain ⟨i,ii,eq⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
    let k : Fin n := ⟨i,by rw [enum_perm_len xs hx] at ii; exact ii⟩
    have ki : xs[k.val]?=some j := by
      change xs[i]?=some j
      rw [List.getElem?_eq_getElem ii,eq]
    rw [column_replace_factor M j k _ xs hx ki,null,Semiring.zero_mul]
  have r := determinant_replace_column_linear M j v
  rw [zeroLeft] at r
  let f := fun k=>v k*listDet (replaceCol M j (fun i=>M i k))
  have ne : ∀ k∈(List.finRange n).erase j,f k=0 := by
    intro k hk
    have kj := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have eq : ∀ t,replaceCol M j (fun i=>M i k) t j=replaceCol M j (fun i=>M i k) t k := by
      intro t; simp [replaceCol,kj]
    unfold f
    rw [canonical_det_equal_columns_zero _ _ _ (Ne.symm kj) h2 eq,Semiring.mul_zero]
  have pm := sum_perm f (List.perm_cons_erase (List.mem_finRange j))
  rw [List.map_cons,List.sum_cons,sum_map_all_zero _ _ ne,Semiring.add_zero] at pm
  have id : replaceCol M j (fun i=>M i j)=M := by
    funext i k
    by_cases e : k=j
    · subst k; simp [replaceCol]
    · simp [replaceCol,e]
  unfold f at pm
  rw [id] at pm
  have z := r.trans pm
  exact (Field.of_mul_eq_zero z.symm).resolve_left nj

end Algebra

#print axioms swap_word_comm
#print axioms sign_word_flip_values
#print axioms flipped_values_preserve_census
#print axioms column_word_term_neg
#print axioms canonical_det_equal_columns_zero
#print axioms column_replace_factor
#print axioms col_replace_term_linear
#print axioms determinant_replace_column_linear
#print axioms canonical_det_right_null_zero

end CubicDeterminantColumnLaws
