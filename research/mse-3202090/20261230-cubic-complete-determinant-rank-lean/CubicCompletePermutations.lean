
namespace CubicCompletePermutations

def enumerate {A : Type} : List A→List (List A)
  | [] => [[]]
  | a::xs => (enumerate xs).flatMap fun t=>(List.range (t.length+1)).map fun i=>t.insertIdx i a

theorem insertIdx_at_append {A : Type} (a : A) (s t : List A) :
    (s++t).insertIdx s.length a=s++a::t := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.cons_append,List.length_cons,List.insertIdx_succ_cons,ih]

theorem enum_mem_perm {A : Type} (xs ys : List A) : ys∈enumerate xs ↔ ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp [enumerate]
  | cons a xs ih =>
    constructor
    · intro h
      obtain ⟨t,ht,r⟩ := List.mem_flatMap.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
      exact (List.perm_insertIdx a t (Nat.le_of_lt_succ (List.mem_range.mp hj))).trans
        (List.Perm.cons a ((ih t).mp ht))
    · intro hp
      have am : a∈ys := hp.mem_iff.mpr List.mem_cons_self
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp am
      have p0 : (s++a::t).Perm (a::(s++t)) := List.perm_middle
      have pt := (p0.symm.trans hp).cons_inv
      apply List.mem_flatMap.mpr
      refine ⟨s++t,(ih _).mpr pt,List.mem_map.mpr ⟨s.length,?_,insertIdx_at_append a s t⟩⟩
      exact List.mem_range.mpr (by simp [List.length_append]; omega)

theorem insertIdx_unique_of_missing {A : Type} (a : A) (xs ys : List A) (i j : Nat)
    (ix : i≤xs.length) (jy : j≤ys.length) (hx : a∉xs) (hy : a∉ys)
    (eq : xs.insertIdx i a=ys.insertIdx j a) :
    i=j ∧ xs=ys := by
  have e0 : (xs.insertIdx i a)[i]? = some a := by rw [List.getElem?_insertIdx_self,if_pos ix]
  have e1 : (ys.insertIdx j a)[j]? = some a := by rw [List.getElem?_insertIdx_self,if_pos jy]
  have s : i=j := by
    apply Nat.le_antisymm
    · by_cases le : i≤j
      · exact le
      · have lt : j<i := Nat.lt_of_not_ge le
        rw [←eq,List.getElem?_insertIdx_of_lt lt] at e1
        exact False.elim (hx (List.mem_of_getElem? e1))
    · by_cases le : j≤i
      · exact le
      · have lt : i<j := Nat.lt_of_not_ge le
        rw [eq,List.getElem?_insertIdx_of_lt lt] at e0
        exact False.elim (hy (List.mem_of_getElem? e0))
  subst j
  have z := congrArg (fun l:List A=>l.eraseIdx i) eq
  simpa only [List.eraseIdx_insertIdx_self] using And.intro (rfl : i=i) z

theorem enum_nodup {A : Type} (xs : List A) (hn : xs.Nodup) : (enumerate xs).Nodup := by
  induction xs with
  | nil => simp [enumerate]
  | cons a xs ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp hn
    have aux (ls : List (List A)) (nd : ls.Nodup) (hs : ls ⊆ enumerate xs) :
        (ls.flatMap fun t=>(List.range (t.length+1)).map (fun j=>t.insertIdx j a)).Nodup := by
      induction ls with
      | nil => exact List.nodup_nil
      | cons t ts it =>
        obtain ⟨no,nT⟩ := List.nodup_cons.mp nd
        have ant : a∉t := fun m=>na (((enum_mem_perm xs t).mp (hs List.mem_cons_self)).mem_iff.mp m)
        have htail : ts ⊆ enumerate xs := by
          intro z hz; exact hs (List.mem_cons_of_mem t hz)
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨?_,it nT htail,?_⟩
        · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {i j} ei ej en ee=>en ?_)
            (List.nodup_iff_pairwise_ne.mp List.nodup_range)
          exact (insertIdx_unique_of_missing a t t i j
            (Nat.le_of_lt_succ (List.mem_range.mp ei)) (Nat.le_of_lt_succ (List.mem_range.mp ej)) ant ant ee).1
        · intro u hu v hv eq
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
          obtain ⟨r,hr,rv⟩ := List.mem_flatMap.mp hv
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rv
          have ar : a∉r := fun h=>na (((enum_mem_perm xs r).mp (htail hr)).mem_iff.mp h)
          have eqr := (insertIdx_unique_of_missing a t r i j
            (Nat.le_of_lt_succ (List.mem_range.mp hi)) (Nat.le_of_lt_succ (List.mem_range.mp hj)) ant ar eq).2
          exact no (eqr.symm ▸ hr)
    exact aux _ (ih nt) (fun {_} h=>h)

def inversions {n : Nat} : List (Fin n)→Nat
  | [] => 0
  | i::is => (is.filter (fun j=>decide (j.val<i.val))).length+inversions is

def enumPermLists (n : Nat) : List (List (Fin n)) := enumerate (List.finRange n)

theorem enum_perm_len {n : Nat} (xs : List (Fin n)) (h : xs∈enumPermLists n) :
    xs.length=n := by
  have p := (enum_mem_perm (List.finRange n) xs).mp h
  simpa only [List.length_finRange] using p.length_eq

def listPermutation {n : Nat} (xs : List (Fin n)) (h : xs∈enumPermLists n) :
    CubicPermutationWindow.SignedPermutation n where
  fn := fun i => xs[i.val]'(by rw [enum_perm_len xs h]; exact i.isLt)
  inj := by
    intro i j e
    have p := (enum_mem_perm (List.finRange n) xs).mp h
    have nd := p.symm.nodup (List.nodup_finRange n)
    have il : i.val<xs.length := by rw [p.length_eq,List.length_finRange]; exact i.isLt
    have jl : j.val<xs.length := by rw [p.length_eq,List.length_finRange]; exact j.isLt
    apply Fin.ext
    apply (List.getElem?_inj il nd).mp
    rw [List.getElem?_eq_getElem il,List.getElem?_eq_getElem jl]
    exact congrArg some e
  surj := by
    intro i
    have p := (enum_mem_perm (List.finRange n) xs).mp h
    have m : i∈xs := p.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨j,jl,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨⟨j,by rwa [enum_perm_len xs h] at jl⟩,rfl⟩
  sign := (-1:Int)^(inversions xs)

def completePerms (n : Nat) : List (CubicPermutationWindow.SignedPermutation n) :=
  (enumPermLists n).attach.map (fun x=>listPermutation x.val x.property)

theorem complete_perms_contains {n : Nat} (f : Fin n→Fin n) (hi : Function.Injective f)
    (hs : Function.Surjective f) :
    ∃ p∈completePerms n,p.fn=f := by
  let xs := (List.finRange n).map f
  have h : xs∈enumPermLists n := (enum_mem_perm _ _).mpr (CubicPermutationWindow.finRange_perm ⟨f,hi,hs,1⟩)
  refine ⟨listPermutation xs h,List.mem_map.mpr ⟨⟨xs,h⟩,List.mem_attach _ _,rfl⟩,?_⟩
  funext i
  simp only [listPermutation,xs,List.getElem_map,List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

theorem complete_perms_nonempty (n : Nat) : completePerms n≠[] := by
  obtain ⟨p,m,_⟩ := complete_perms_contains (fun i : Fin n=>i) (fun _ _ z=>z) (fun x=>⟨x,rfl⟩)
  intro z
  rw [z] at m
  exact List.not_mem_nil m

theorem list_permutation_fns_injective {n : Nat} (x y : List (Fin n))
    (hx : x∈enumPermLists n) (hy : y∈enumPermLists n)
    (e : (listPermutation x hx).fn=(listPermutation y hy).fn) : x=y := by
  have lx := enum_perm_len x hx
  have ly := enum_perm_len y hy
  apply List.ext_getElem
  · omega
  · intro i il ir
    let j : Fin n := ⟨i,by omega⟩
    exact congrFun e j

theorem complete_perms_no_repeated_functions (n : Nat) :
    (completePerms n).Pairwise (fun p q=>p.fn≠q.fn) := by
  unfold completePerms
  rw [List.map_attach_eq_pmap,List.pairwise_pmap]
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  exact (List.nodup_iff_pairwise_ne.mp nd).imp
    (fun h hx hy eq=>h (list_permutation_fns_injective _ _ hx hy eq))

#print axioms enum_mem_perm
#print axioms insertIdx_unique_of_missing
#print axioms enum_nodup
#print axioms enum_perm_len
#print axioms complete_perms_contains
#print axioms complete_perms_nonempty
#print axioms list_permutation_fns_injective
#print axioms complete_perms_no_repeated_functions


def wordSign {n : Nat} (xs : List (Fin n)) : Int := (-1:Int)^inversions xs

theorem inv_head_swap_delta {n : Nat} (a b : Fin n) (t : List (Fin n))
    (h : a.val<b.val) : inversions (b::a::t)=inversions (a::b::t)+1 := by
  have nh : ¬b.val<a.val := by omega
  simp [inversions,h,nh] <;> omega

theorem sign_head_swap {n : Nat} (a b : Fin n) (t : List (Fin n)) (h : a≠b) :
    wordSign (a::b::t)= -wordSign (b::a::t) := by
  have ht : a.val≠b.val := fun he=>h (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne ht with hx|hy
  · have hh := inv_head_swap_delta a b t hx
    unfold wordSign
    rw [hh,Int.pow_succ,Int.mul_neg,Int.mul_one,Int.neg_neg]
  · have hh := inv_head_swap_delta b a t hy
    unfold wordSign
    rw [hh,Int.pow_succ,Int.mul_neg,Int.mul_one]

theorem sign_prefix_neg {n : Nat} (pre x y : List (Fin n))
    (pm : x.Perm y) (neg : wordSign x= -wordSign y) :
    wordSign (pre++x)= -wordSign (pre++y) := by
  induction pre with
  | nil => exact neg
  | cons a pre ih =>
    have pm' := List.Perm.append_left pre pm
    have c := (pm'.filter (fun z : Fin n=>decide (z.val<a.val))).length_eq
    change wordSign (a::(pre++x))= -wordSign (a::(pre++y))
    simp only [wordSign,inversions,Int.pow_add] at ⊢
    change ((-1:Int)^((pre++x).filter (fun z : Fin n=>decide (z.val<a.val))).length)*
      wordSign (pre++x) =
      -(((-1:Int)^((pre++y).filter (fun z : Fin n=>decide (z.val<a.val))).length)*wordSign (pre++y))
    rw [c,ih,Int.mul_neg]

theorem gap_swap_perm {n : Nat} (a b : Fin n) (m t : List (Fin n)) :
    (a::(m++b::t)).Perm (b::(m++a::t)) := by
  have pb : (m++b::t).Perm (b::(m++t)) := List.perm_middle
  have pa : (m++a::t).Perm (a::(m++t)) := List.perm_middle
  exact (List.Perm.cons a pb).trans ((List.Perm.swap b a _).trans (List.Perm.cons b pa.symm))

theorem sign_gap_swap {n : Nat} (a b : Fin n) (m t : List (Fin n))
    (ab : a≠b) (am : a∉m) (bm : b∉m) :
    wordSign (a::(m++b::t))= -wordSign (b::(m++a::t)) := by
  induction m with
  | nil => exact sign_head_swap a b t ab
  | cons c m ih =>
    have ac : a≠c := fun z=>am (List.mem_cons.mpr (Or.inl z))
    have bc : b≠c := fun z=>bm (List.mem_cons.mpr (Or.inl z))
    have s0 := sign_head_swap a c (m++b::t) ac
    have si := ih (fun h=>am (List.mem_cons_of_mem c h)) (fun h=>bm (List.mem_cons_of_mem c h))
    have s1 := sign_prefix_neg [c] (a::(m++b::t)) (b::(m++a::t)) (gap_swap_perm a b m t) si
    have s2 := sign_head_swap c b (m++a::t) bc.symm
    simp only [List.cons_append,List.nil_append] at s1
    change wordSign (a::c::(m++b::t))= -wordSign (b::c::(m++a::t))
    rw [s0,s1,s2]
    simp

theorem sign_any_transposition {n : Nat} (a b : Fin n) (pre m t : List (Fin n))
    (ab : a≠b) (am : a∉m) (bm : b∉m) :
    wordSign (pre++a::(m++b::t))= -wordSign (pre++b::(m++a::t)) :=
  sign_prefix_neg pre _ _ (gap_swap_perm a b m t) (sign_gap_swap a b m t ab am bm)

#print axioms inv_head_swap_delta
#print axioms sign_head_swap
#print axioms sign_prefix_neg
#print axioms gap_swap_perm
#print axioms sign_gap_swap
#print axioms sign_any_transposition

end CubicCompletePermutations
