
namespace CubicDeterminantListLaws

open CubicCompletePermutations Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def swapIndex (i j k : Nat) : Nat := if k=i then j else if k=j then i else k

def swapWord {n : Nat} (i j : Nat) (xs : List (Fin n)) : List (Fin n) :=
  match xs[i]?,xs[j]? with
  | some a,some b => (xs.set i b).set j a
  | _,_ => xs

theorem swap_word_length {n : Nat} (i j : Nat) (xs : List (Fin n)) :
    (swapWord i j xs).length=xs.length := by
  unfold swapWord
  split <;> simp

theorem swap_word_perm {n : Nat} (i j : Nat) (xs : List (Fin n)) :
    (swapWord i j xs).Perm xs := by
  by_cases hi : i<xs.length
  · by_cases hj : j<xs.length
    · rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
      exact List.set_set_perm hi hj
    · simp [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hj)]
  · simp [swapWord,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)]

theorem swap_at_lookup {n : Nat} (xs : List (Fin n)) (i j k : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (hne : i≠j) :
    (swapWord i j xs)[k]?=xs[swapIndex i j k]? := by
  rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  change ((xs.set i xs[j]).set j xs[i])[k]?=xs[swapIndex i j k]?
  by_cases ki : k=i
  · subst k
    rw [List.getElem?_set_ne (Ne.symm hne),List.getElem?_set_self hi]
    simp [swapIndex,List.getElem?_eq_getElem hj]
  · by_cases kj : k=j
    · subst k
      rw [List.getElem?_set_self (by simpa using hj)]
      simp [swapIndex,ki,List.getElem?_eq_getElem hi]
    · rw [List.getElem?_set_ne (Ne.symm kj),List.getElem?_set_ne (Ne.symm ki)]
      simp [swapIndex,ki,kj]

theorem swap_index_twice (i j k : Nat) :
    swapIndex i j (swapIndex i j k)=k := by
  by_cases z : i=j
  · subst j
    by_cases h : k=i <;> simp [swapIndex,h]
  · by_cases ki : k=i
    · simp [swapIndex,ki,Ne.symm z]
    · by_cases kj : k=j
      · simp [swapIndex,kj]
      · simp [swapIndex,ki,kj]

theorem swap_word_cancel {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (hne : i≠j) :
    swapWord i j (swapWord i j xs)=xs := by
  apply List.ext_getElem?
  intro k
  rw [swap_at_lookup _ _ _ _ (by simpa [swap_word_length] using hi)
    (by simpa [swap_word_length] using hj) hne,
    swap_at_lookup _ _ _ _ hi hj hne,swap_index_twice]

theorem word_split_at_pair {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (ij : i<j) :
    xs=xs.take i++xs[i]::(xs.take j).drop (i+1)++xs[j]::xs.drop (j+1) := by
  simp only [List.getElem_cons_drop,List.append_assoc,List.cons_append]
  rw [←List.drop_append_of_le_length]
  · simp
  · simp; omega

theorem sign_swap_of_increasing_indices {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (ij : i<j) (nd : xs.Nodup) :
    wordSign (swapWord i j xs)= -wordSign xs := by
  let pre := xs.take i
  let mid := (xs.take j).drop (i+1)
  let tail := xs.drop (j+1)
  let a := xs[i]
  let b := xs[j]
  have de : xs=pre++(a::(mid++b::tail)) := by
    simpa only [List.cons_append,List.append_assoc,pre,mid,tail,a,b] using word_split_at_pair xs i j hi hj ij
  have preLen : pre.length=i := by simp [pre,List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
  have midLen : mid.length=j-(i+1) := by simp [mid,List.length_take,Nat.min_eq_left (Nat.le_of_lt hj)]
  have body : (pre++(b::mid)).length=j := by simp [List.length_append,preLen,midLen]; omega
  have dn : (pre++(a::(mid++b::tail))).Nodup := de ▸ nd
  have bn : (a::(mid++b::tail)).Nodup := (List.nodup_append.mp dn).2.1
  have ss := List.nodup_cons.mp bn
  have am : a∉mid := fun m=>ss.1 (List.mem_append_left (b::tail) m)
  have bm : b∉mid := by
    intro m
    exact (List.nodup_append.mp ss.2).2.2 b m b List.mem_cons_self rfl
  have ab : a≠b := by
    intro z
    apply ss.1
    rw [z]
    exact List.mem_append_right mid List.mem_cons_self
  have seteq : swapWord i j xs=pre++(b::(mid++a::tail)) := by
    rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    change (xs.set i b).set j a=_
    rw [congrArg (fun t : List (Fin n)=>t.set i b) de]
    rw [List.set_append_right (s:=pre) _ _ (by omega),show i-pre.length=0 by omega,List.set_cons_zero]
    have cat : pre++(b::(mid++b::tail))=(pre++(b::mid))++b::tail := by
      simp only [List.append_assoc,List.cons_append]
    rw [cat,List.set_append_right (s:=pre++(b::mid)) _ _ (by rw [body]; exact Nat.le_refl _),
      show j-(pre++(b::mid)).length=0 by omega,List.set_cons_zero]
    simp only [List.append_assoc,List.cons_append]
  have s := sign_any_transposition a b pre mid tail ab am bm
  rw [seteq,congrArg wordSign de,s,Int.neg_neg]

theorem swapped_words_preserve_census (n : Nat) (i j : Fin n) (hne : i≠j) :
    ((enumPermLists n).map (swapWord i.val j.val)).Perm (enumPermLists n) := by
  have ne : i.val≠j.val := fun e=>hne (Fin.ext e)
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  have swmem : ∀ x∈enumPermLists n,swapWord i.val j.val x∈enumPermLists n := by
    intro x hx
    apply (enum_mem_perm _ _).mpr
    exact (swap_word_perm _ _ _).trans ((enum_mem_perm _ _).mp hx)
  have rev : ∀ x∈enumPermLists n,swapWord i.val j.val (swapWord i.val j.val x)=x := by
    intro x hx
    have len := enum_perm_len x hx
    exact swap_word_cancel x _ _ (by rw [len]; exact i.isLt) (by rw [len]; exact j.isLt) ne
  have sd : ((enumPermLists n).map (swapWord i.val j.val)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb no e=>no (by
      have t := congrArg (swapWord i.val j.val) e
      rwa [rev a ha,rev b hb] at t)) (List.nodup_iff_pairwise_ne.mp nd)
  apply (List.perm_ext_iff_of_nodup sd nd).mpr
  intro x
  constructor
  · intro e
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
    exact swmem y hy
  · intro hx
    exact List.mem_map.mpr ⟨swapWord i.val j.val x,swmem x hx,rev x hx⟩

def flip {n : Nat} (i j k : Fin n) : Fin n := if k=i then j else if k=j then i else k

theorem flip_twice {n : Nat} (i j k : Fin n) : flip i j (flip i j k)=k := by
  by_cases h : i=j
  · subst j
    by_cases ki : k=i <;> simp [flip,ki]
  · by_cases ki : k=i
    · simp [flip,ki,Ne.symm h]
    · by_cases kj : k=j
      · simp [flip,kj]
      · simp [flip,ki,kj]

theorem flip_val {n : Nat} (i j k : Fin n) :
    (flip i j k).val=swapIndex i.val j.val k.val := by
  by_cases ki : k=i
  · simp [flip,swapIndex,ki]
  · by_cases kj : k=j
    · subst k
      have kk : j.val≠i.val := fun z=>ki (Fin.ext z)
      simp [flip,swapIndex,ki,kk]
    · have kk0 : k.val≠i.val := fun z=>ki (Fin.ext z)
      have kk1 : k.val≠j.val := fun z=>kj (Fin.ext z)
      simp [flip,swapIndex,ki,kj,kk0,kk1]

section Algebra

variable {F : Type} [Field F]

def rowWordTerm {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n)) : F :=
  (wordSign xs:F)*((List.finRange n).map (fun i=>M i ((xs[i.val]?).getD i))).prod

def listDet {n : Nat} (M : Fin n→Fin n→F) : F :=
  ((enumPermLists n).map (rowWordTerm M)).sum

theorem product_perm {J : Type} (f : J→F) {xs ys : List J} (hp : xs.Perm ys) :
    (xs.map f).prod=(ys.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap x y z => simp only [List.map_cons,List.prod_cons]; grind only
  | trans p q ih jp => exact ih.trans jp

theorem sum_perm {J : Type} (f : J→F) {xs ys : List J} (hp : xs.Perm ys) :
    (xs.map f).sum=(ys.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y z => simp only [List.map_cons,List.sum_cons]; grind only
  | trans p q ih jp => exact ih.trans jp

theorem swap_term_neg {n : Nat} (M : Fin n→Fin n→F) (xs : List (Fin n))
    (i j : Fin n) (ij : i.val<j.val) (hx : xs∈enumPermLists n)
    (eq : ∀ t, M i t=M j t) :
    rowWordTerm M (swapWord i.val j.val xs)= -rowWordTerm M xs := by
  have nd := ((enum_mem_perm (List.finRange n) xs).mp hx).symm.nodup (List.nodup_finRange n)
  have l := enum_perm_len xs hx
  have pi : i.val<xs.length := by rw [l]; exact i.isLt
  have pj : j.val<xs.length := by rw [l]; exact j.isLt
  have nk : i.val≠j.val := Nat.ne_of_lt ij
  have sg := sign_swap_of_increasing_indices xs i.val j.val pi pj ij nd
  have nr : ∀ k t, M k t=M (flip i j k) t := by
    intro k t
    by_cases ki : k=i
    · subst k
      simpa [flip] using eq t
    · by_cases kj : k=j
      · subst k
        simpa [flip,ki] using (eq t).symm
      · simp [flip,ki,kj]
  have sw_inj : Function.Injective (flip i j) := by
    intro a b e
    have z := congrArg (flip i j) e
    simpa only [flip_twice] using z
  have sw_surj : Function.Surjective (flip i j) := fun a=>⟨flip i j a,flip_twice _ _ _⟩
  have pp := product_perm (fun k : Fin n=>M k (xs[k.val]?.getD k))
    (CubicPermutationWindow.finRange_perm ⟨flip i j,sw_inj,sw_surj,1⟩)
  have z : ((List.finRange n).map (fun k=>M k ((swapWord i.val j.val xs)[k.val]?.getD k))).prod =
      ((List.finRange n).map (fun k=>M (flip i j k) (xs[(flip i j k).val]?.getD (flip i j k)))).prod := by
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [swap_at_lookup xs i.val j.val k.val pi pj nk,←flip_val]
    have hh : (flip i j k).val<xs.length := by rw [l]; exact (flip i j k).isLt
    rw [List.getElem?_eq_getElem hh,Option.getD_some,Option.getD_some,nr]
  have pro : ((List.finRange n).map (fun k=>M k ((swapWord i.val j.val xs)[k.val]?.getD k))).prod =
      ((List.finRange n).map (fun k=>M k (xs[k.val]?.getD k))).prod := by
    rw [z]
    simpa only [List.map_map,Function.comp_def] using pp
  rw [rowWordTerm,rowWordTerm,sg,Ring.intCast_neg,pro,Ring.neg_mul]

theorem sum_negated_words {A : Type} (f : A→F) (xs : List A) :
    (xs.map (fun x=> -f x)).sum= -(xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem canonical_det_equal_row_zero {n : Nat} (M : Fin n→Fin n→F) (i j : Fin n)
    (hne : i≠j) (h2 : (2:F)≠0) (eq : ∀ t,M i t=M j t) :
    listDet M=0 := by
  have ne : i.val≠j.val := fun e=>hne (Fin.ext e)
  suffices step : ∀ a b : Fin n,a.val<b.val → (∀ t,M a t=M b t) → listDet M=0 by
    rcases Nat.lt_or_gt_of_ne ne with z|z
    · exact step i j z eq
    · exact step j i z (fun t=>(eq t).symm)
  intro a b ab h
  have ep := sum_perm (rowWordTerm M) (swapped_words_preserve_census n a b (fun e=>Nat.ne_of_lt ab (congrArg Fin.val e)))
  simp only [List.map_map,Function.comp_def] at ep
  have mp : ((enumPermLists n).map (fun xs=>rowWordTerm M (swapWord a.val b.val xs))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M xs)) := by
    apply List.map_congr_left
    intro xs hx
    exact swap_term_neg M xs a b ab hx h
  rw [mp,sum_negated_words] at ep
  change -(listDet M)=listDet M at ep
  have e0 : 2*listDet M=0 := by grind only
  exact (Field.of_mul_eq_zero e0).resolve_left h2

#print axioms swap_word_length
#print axioms swap_word_perm
#print axioms swap_at_lookup
#print axioms swap_word_cancel
#print axioms word_split_at_pair
#print axioms sign_swap_of_increasing_indices
#print axioms swapped_words_preserve_census
#print axioms flip_twice
#print axioms flip_val
#print axioms product_perm
#print axioms sum_perm
#print axioms swap_term_neg
#print axioms sum_negated_words
#print axioms canonical_det_equal_row_zero


def rowScaled {n : Nat} (v : Fin n→F) (M : Fin n→Fin n→F) : Fin n→Fin n→F :=
  fun i j=>v i*M i j

theorem product_map_pair {A : Type} (s : List A) (f g : A→F) :
    (s.map (fun x=>f x*g x)).prod=(s.map f).prod*(s.map g).prod := by
  induction s with
  | nil => simp only [List.map_nil,List.prod_nil,Semiring.one_mul]
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    grind only

theorem sum_map_mul_left {A : Type} (s : List A) (v : F) (f : A→F) :
    (s.map (fun x=>v*f x)).sum=v*(s.map f).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.mul_zero]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_map_mul_right {A : Type} (s : List A) (v : F) (f : A→F) :
    (s.map (fun x=>f x*v)).sum=(s.map f).sum*v := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.zero_mul]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_map_all_zero {A : Type} (s : List A) (f : A→F) (h : ∀ x∈s,f x=0) :
    (s.map f).sum=0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,
      ih (fun x hx=>h x (List.mem_cons_of_mem a hx))]
    exact Semiring.add_zero _

theorem canonical_det_scale {n : Nat} (v : Fin n→F) (M : Fin n→Fin n→F) :
    listDet (rowScaled v M)=((List.finRange n).map v).prod * listDet M := by
  unfold listDet
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  unfold rowWordTerm rowScaled
  rw [product_map_pair]
  grind only

theorem canonical_det_scaled_zero {n : Nat} (v : Fin n→F) (M : Fin n→Fin n→F)
    (h : listDet M=0) : listDet (rowScaled v M)=0 := by
  rw [canonical_det_scale,h,Semiring.mul_zero]

def replaceRow {n : Nat} (M : Fin n→Fin n→F) (i : Fin n) (v : Fin n→F) :
    Fin n→Fin n→F := fun j k=>if j=i then v k else M j k

def rowResidual {n : Nat} (M : Fin n→Fin n→F) (i : Fin n) (xs : List (Fin n)) : F :=
  (wordSign xs:F)*
    (((List.finRange n).erase i).map (fun j=>M j ((xs[j.val]?).getD j))).prod

theorem row_replace_factor {n : Nat} (M : Fin n→Fin n→F) (i : Fin n)
    (v : Fin n→F) (xs : List (Fin n)) :
    rowWordTerm (replaceRow M i v) xs = v ((xs[i.val]?).getD i)*rowResidual M i xs := by
  let f := fun j=>replaceRow M i v j ((xs[j.val]?).getD j)
  have e := product_perm f ((List.perm_cons_erase (List.mem_finRange i)).symm)
  have h0 : f i=v ((xs[i.val]?).getD i) := by simp [f,replaceRow]
  have h1 : (((List.finRange n).erase i).map f)=
      (((List.finRange n).erase i).map (fun j=>M j ((xs[j.val]?).getD j))) := by
    apply List.map_congr_left
    intro j hj
    have ne := ((List.nodup_finRange n).mem_erase_iff.mp hj).1
    simp [f,replaceRow,ne]
  simp only [List.map_cons,List.prod_cons,h0,h1] at e
  unfold rowWordTerm rowResidual
  change (wordSign xs:F)*((List.finRange n).map f).prod=_
  rw [←e]
  grind only

theorem sum_map_add {I : Type} (xs : List I) (f g : I→F) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.add_zero]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_exchange {I J : Type} (xs : List I) (ys : List J) (f : I→J→F) :
    (xs.map (fun i=>(ys.map (f i)).sum)).sum =
      (ys.map (fun j=>(xs.map (fun i=>f i j)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    symm
    exact sum_map_all_zero _ _ (fun _ _=>rfl)
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_map_add ys _ _).symm

def finiteWeightedRows {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F) :
    Fin n→F := fun j=>((List.finRange n).map (fun k=>v k*M k j)).sum

theorem determinant_replace_row_linear {n : Nat} (M : Fin n→Fin n→F) (i : Fin n) (v : Fin n→F) :
    listDet (replaceRow M i (finiteWeightedRows M v)) =
      ((List.finRange n).map (fun k=>v k*listDet (replaceRow M i (M k)))).sum := by
  unfold listDet
  have le : ((enumPermLists n).map (rowWordTerm (replaceRow M i (finiteWeightedRows M v)))).sum =
      ((enumPermLists n).map (fun xs=>((List.finRange n).map (fun k=>
        (v k*M k ((xs[i.val]?).getD i))*rowResidual M i xs)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro xs _
    rw [row_replace_factor]
    exact (sum_map_mul_right _ _ _).symm
  rw [le,sum_exchange]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro k hk
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs hx
  rw [row_replace_factor]
  grind only

theorem canonical_det_left_null_zero {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F)
    (h2 : (2:F)≠0) (nv : ∃ i,v i≠0) (null : ∀ j,finiteWeightedRows M v j=0) :
    listDet M=0 := by
  obtain ⟨i,ni⟩ := nv
  have zeroLeft : listDet (replaceRow M i (finiteWeightedRows M v))=0 := by
    unfold listDet
    apply sum_map_all_zero
    intro xs h
    rw [row_replace_factor,null,Semiring.zero_mul]
  have r := determinant_replace_row_linear M i v
  rw [zeroLeft] at r
  let f := fun k=>v k*listDet (replaceRow M i (M k))
  have ne : ∀ k∈(List.finRange n).erase i,f k=0 := by
    intro k hk
    have ki := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have eq : ∀ t,replaceRow M i (M k) i t=replaceRow M i (M k) k t := by
      intro t; simp [replaceRow,ki]
    rw [show f k=v k*listDet (replaceRow M i (M k)) from rfl]
    rw [canonical_det_equal_row_zero _ _ _ (Ne.symm ki) h2 eq,Semiring.mul_zero]
  have pm := sum_perm f (List.perm_cons_erase (List.mem_finRange i))
  rw [List.map_cons,List.sum_cons,sum_map_all_zero _ _ ne,Semiring.add_zero] at pm
  have id : replaceRow M i (M i)=M := by
    funext j t
    by_cases e : j=i
    · subst j; simp [replaceRow]
    · simp [replaceRow,e]
  unfold f at pm
  rw [id] at pm
  have z := r.trans pm
  exact (Field.of_mul_eq_zero z.symm).resolve_left ni

#print axioms canonical_det_scale
#print axioms canonical_det_scaled_zero
#print axioms row_replace_factor
#print axioms determinant_replace_row_linear
#print axioms canonical_det_left_null_zero

end Algebra
end CubicDeterminantListLaws
