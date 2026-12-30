
namespace CubicDeterminantPivot

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws
attribute [local instance] Lean.Grind.Ring.intCast

theorem map_insertIdx_preserved {A B : Type} (f : A→B) (xs : List A) (i : Nat) (a : A) :
    (xs.insertIdx i a).map f=(xs.map f).insertIdx i (f a) := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.insertIdx_succ_cons,List.map_cons,ih]

theorem enumerate_commutes_map {A B : Type} (f : A→B) (xs : List A) :
    enumerate (xs.map f)=(enumerate xs).map (fun t=>t.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,enumerate,ih,List.flatMap_map,List.map_flatMap,List.length_map,
      List.map_map,Function.comp_def,map_insertIdx_preserved]

theorem inversions_succ_map {n : Nat} (xs : List (Fin n)) :
    inversions (xs.map Fin.succ)=inversions xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [inversions,List.filter_map,Function.comp_def,ih]

theorem wordSign_zero_succ {n : Nat} (xs : List (Fin n)) :
    wordSign (0::xs.map Fin.succ)=wordSign xs := by
  have hz : (xs.map Fin.succ).filter (fun _=>false)=[] := List.filter_eq_nil_iff.mpr (by simp)
  simp [wordSign,inversions,inversions_succ_map,hz]

section Algebra

variable {F : Type} [Field F]

def tailMatrix {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (i j : Fin n) : F := M i.succ j.succ

theorem term_head_zero {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (xs : List (Fin n))
    (hx : xs∈enumPermLists n) :
    rowWordTerm M (0::xs.map Fin.succ)=M 0 0*rowWordTerm (tailMatrix M) xs := by
  have e : ((List.finRange n).map (fun i =>
      M i.succ (((0::xs.map Fin.succ)[i.succ.val]?).getD i.succ))) =
      ((List.finRange n).map (fun i =>tailMatrix M i ((xs[i.val]?).getD i))) := by
    apply List.map_congr_left
    intro i hi
    have id : i.val<xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    simp [Fin.val_succ, List.getElem?_map,List.getElem?_eq_getElem id,tailMatrix]
  simp only [rowWordTerm,wordSign_zero_succ,List.finRange_succ,List.map_cons,List.map_map,
    Function.comp_def,List.prod_cons,Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,e]
  grind only

theorem zero_factor_kills_term {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n)) (i : Fin n)
    (h : M i ((xs[i.val]?).getD i)=0) : rowWordTerm M xs=0 := by
  unfold rowWordTerm
  have p := product_perm (fun k : Fin n=>M k (xs[k.val]?.getD k)) (List.perm_cons_erase (List.mem_finRange i))
  simp only [List.map_cons,List.prod_cons,h,Semiring.zero_mul] at p
  rw [p,Semiring.mul_zero]

theorem term_other_zero {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (xs : List (Fin n))
    (hx : xs∈enumPermLists n) (j : Nat) (hpos : 0<j) (hsize : j<n+1)
    (hz : ∀ i : Fin (n+1), i≠0 → M i 0=0) :
    rowWordTerm M ((xs.map Fin.succ).insertIdx j 0)=0 := by
  let i : Fin (n+1) := ⟨j,hsize⟩
  have t : j≤(xs.map Fin.succ).length := by rw [List.length_map,enum_perm_len xs hx]; omega
  apply zero_factor_kills_term M _ i
  change M i (((xs.map Fin.succ).insertIdx j 0)[j]?.getD i)=0
  rw [List.getElem?_insertIdx_self,if_pos t,Option.getD_some]
  exact hz i (fun e=>Nat.ne_of_gt hpos (congrArg Fin.val e))

theorem head_insertion_sum {n : Nat} (M : Fin (n+1)→Fin (n+1)→F) (xs : List (Fin n))
    (hx : xs∈enumPermLists n) (hz : ∀ i : Fin (n+1),i≠0 → M i 0=0) :
    ((List.range ((xs.map Fin.succ).length+1)).map (fun j=>
      rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum =
      M 0 0*rowWordTerm (tailMatrix M) xs := by
  rw [List.length_map,enum_perm_len xs hx,List.range_succ_eq_map,List.map_cons,List.sum_cons]
  change rowWordTerm M (0::xs.map Fin.succ)+
    (((List.range n).map Nat.succ).map (fun j=>rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum=_
  have h0 : (((List.range n).map Nat.succ).map (fun j=>rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum=0 := by
    apply sum_map_all_zero
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact term_other_zero M xs hx (k+1) (Nat.succ_pos k)
      (Nat.succ_lt_succ (List.mem_range.mp hk)) hz
  rw [h0,Semiring.add_zero,term_head_zero M xs hx]

theorem field_sum_append {T : Type} (xs ys : List T) (f : T→F) :
    ((xs++ys).map f).sum=(xs.map f).sum+(ys.map f).sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.map_nil,List.sum_nil]; grind only
  | cons a xs ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih]
    grind only

theorem field_sum_flatMap {T J : Type} (xs : List T) (f : T→List J) (g : J→F) :
    ((xs.flatMap f).map g).sum=(xs.map (fun x=>((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,field_sum_append,List.map_cons,List.sum_cons,ih]

theorem det_first_column_pivot {n : Nat} (M : Fin (n+1)→Fin (n+1)→F)
    (hz : ∀ i : Fin (n+1),i≠0 → M i 0=0) :
    listDet M=M 0 0*listDet (tailMatrix M) := by
  unfold listDet enumPermLists
  rw [List.finRange_succ,enumerate,enumerate_commutes_map,List.flatMap_map,field_sum_flatMap,
    ←sum_map_mul_left]
  apply congrArg (fun xs : List F=>xs.sum)
  apply List.map_congr_left
  intro xs hx
  simpa only [List.map_map,Function.comp_def] using head_insertion_sum M xs hx hz

end Algebra

#print axioms map_insertIdx_preserved
#print axioms enumerate_commutes_map
#print axioms inversions_succ_map
#print axioms wordSign_zero_succ
#print axioms term_head_zero
#print axioms zero_factor_kills_term
#print axioms term_other_zero
#print axioms head_insertion_sum
#print axioms field_sum_append
#print axioms field_sum_flatMap
#print axioms det_first_column_pivot

end CubicDeterminantPivot
