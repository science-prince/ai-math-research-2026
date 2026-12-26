import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
namespace A023393Cycles
variable {ι : Type}
def Admits (W : ι → ι → ℤ) (t : ι → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ t j - t i

def walkCost (W : ι → ι → ℤ) : ι → List ι → ℤ
  | _, [] => 0
  | a, b :: ws => W a b + walkCost W b ws

def endpoint : ι → List ι → ι
  | a, [] => a
  | _, b :: ws => endpoint b ws

theorem walk_sound {W : ι → ι → ℤ} {t : ι → ℝ} (a : ι) (ws : List ι)
    (h : Admits W t) : (walkCost W a ws : ℝ) ≤ t (endpoint a ws)-t a := by
  induction ws generalizing a with
  | nil => simp [walkCost,endpoint]
  | cons b ws ih =>
    have hd := h a b
    have he := ih b
    simp only [walkCost,endpoint,Int.cast_add]
    linarith only [hd,he]


theorem reject_if_walk_pos (W : ι → ι → ℤ) (a : ι) (ws : List ι)
    (hc : endpoint a ws = a) (hp : 0 < walkCost W a ws) :
    ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := walk_sound a ws h
  rw [hc,sub_self] at h0
  have hg : (0:ℝ) < (walkCost W a ws : ℝ) := by exact_mod_cast hp
  exact not_le_of_gt hg h0


end A023393Cycles

namespace A023393Orders
open A023393Cycles
variable {ι : Type}
def orderedW (W : ι → ι → ℤ) (C : ℤ) (l : List ι) (i j : Fin l.length) : ℤ :=
  if i.val = j.val then 0 else W (l.get i) (l.get j) - if j.val < i.val then C else 0

def Good (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Prop :=
  ∃ t, Admits (orderedW W C l) t

theorem exists_insert_sublist [BEq ι] [LawfulBEq ι] {p l : List ι}
    (hp : p.Sublist l) (x : ι) (hc : p.count x < l.count x) :
    ∃ i, i≤p.length ∧ (p.insertIdx i x).Sublist l := by
  induction hp with
  | slnil => simp at hc
  | @cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      exact ⟨0,Nat.zero_le _,by simpa only [List.insertIdx_zero] using hs.cons_cons x⟩
    · rw [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i,hI,hi.cons a⟩
  | @cons_cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      simp only [List.count_cons_self,Nat.add_lt_add_iff_right] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons x⟩
    · simp only [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons a⟩

theorem sublist_embedding {p l : List ι} (h : p.Sublist l) :
    ∃ e : Fin p.length → Fin l.length, StrictMono e ∧ ∀ i, l.get (e i) = p.get i := by
  induction h with
  | slnil =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | @cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨fun i => (e i).succ,?_ ,?_⟩
    · intro i j h
      exact Fin.succ_lt_succ_iff.mpr (hs h)
    · intro i
      exact hg i
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨Fin.cases 0 (fun i => (e i).succ),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge le_rfl h).elim
        · intro _; exact Fin.succ_pos _
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge (Fin.zero_le _) h).elim
        · intro h; exact Fin.succ_lt_succ_iff.mpr (hs (Fin.succ_lt_succ_iff.mp h))
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · exact hg k

theorem good_sublist (W : ι → ι → ℤ) (C : ℤ) {p l : List ι} (h : p.Sublist l) :
    Good W C l → Good W C p := by
  rintro ⟨t,ht⟩
  obtain ⟨e,hs,hg⟩ := sublist_embedding h
  refine ⟨t ∘ e,?_⟩
  intro i j
  have hEq : (e i).val = (e j).val ↔ i.val = j.val := by
    constructor
    · intro h
      exact congrArg Fin.val (hs.injective (Fin.ext h))
    · intro h
      exact congrArg (fun v => (e v).val) (Fin.ext h)
  have hLt : (e j).val < (e i).val ↔ j.val < i.val := hs.lt_iff_lt
  have hh : orderedW W C l (e i) (e j) = orderedW W C p i j := by
    simp only [orderedW,hEq,hLt,hg]
  rw [← hh]
  exact ht (e i) (e j)


theorem ordered_index_gaps_admit {W : ι → ι → ℤ} {C : ℤ}
    (l : List ι) (θ : Fin l.length → ℝ)
    (hW : ∀ i j : Fin l.length, i < j →
      (W (l.get i) (l.get j) : ℝ)≤θ j-θ i ∧
      (W (l.get j) (l.get i) : ℝ)≤(C:ℝ)-(θ j-θ i)) : Good W C l := by
  refine ⟨θ,?_⟩
  intro i j
  unfold orderedW
  by_cases h : i.val=j.val
  · have h' : i=j := Fin.ext h
    subst j
    simp
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h' | h'
    · have hW' := (hW i j h').1
      simpa only [if_neg (not_lt_of_gt h'),sub_zero] using hW'
    · rw [if_pos h',Int.cast_sub]
      have hW' := (hW j i h').2
      linarith only [hW']

end A023393Orders

namespace A023393Fast
open A023393Cycles A023393Orders
theorem good_rotate {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p s : List ι) :
    Good W C (p++s) → Good W C (s++p) := by
  rintro ⟨t,ht⟩
  let e (i : Fin (s++p).length) : Fin (p++s).length :=
    if hi : i.val<s.length then ⟨p.length+i.val, by simp only [List.length_append]; omega⟩
    else ⟨i.val-s.length, by have hi' := i.isLt; simp only [List.length_append] at *; omega⟩
  let w (i : Fin (s++p).length) : ℤ := if i.val<s.length then 0 else C
  have get_eq (i : Fin (s++p).length) : (p++s).get (e i) = (s++p).get i := by
    by_cases hi : i.val<s.length
    · simp only [e,dif_pos hi,List.get_eq_getElem]
      rw [List.getElem_append_right (by omega),List.getElem_append_left hi]
      simp
    · simp only [e,dif_neg hi,List.get_eq_getElem]
      have hy := i.isLt
      simp only [List.length_append] at hy
      rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
  have val_left (i : Fin (s++p).length) (hi : i.val<s.length) :
      (e i).val = p.length+i.val := by simp [e,hi]
  have val_right (i : Fin (s++p).length) (hi : ¬ i.val<s.length) :
      (e i).val = i.val-s.length := by simp [e,hi]
  have balance (i j : Fin (s++p).length) :
      orderedW W C (s++p) i j = orderedW W C (p++s) (e i) (e j) + w j - w i := by
    unfold orderedW
    rw [get_eq,get_eq]
    by_cases hi : i.val<s.length <;> by_cases hj : j.val<s.length
    · rw [val_left i hi,val_left j hj]
      have he : p.length+i.val = p.length+j.val ↔ i.val=j.val := by omega
      have hl : p.length+j.val < p.length+i.val ↔ j.val < i.val := by omega
      simp [hl,w,hi,hj]
    · rw [val_left i hi,val_right j hj]
      have hy := j.isLt
      simp only [List.length_append] at hy
      have e1 : i.val≠j.val := by omega
      have e2 : p.length+i.val≠j.val-s.length := by omega
      have l1 : ¬ j.val < i.val := by omega
      have l2 : j.val-s.length<p.length+i.val := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero]
      omega
    · rw [val_right i hi,val_left j hj]
      have hy := i.isLt
      simp only [List.length_append] at hy
      have e1 : i.val≠j.val := by omega
      have e2 : i.val-s.length≠p.length+j.val := by omega
      have l1 : j.val < i.val := by omega
      have l2 : ¬ p.length+j.val < i.val-s.length := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero,add_zero]
    · rw [val_right i hi,val_right j hj]
      have he : i.val-s.length = j.val-s.length ↔ i.val=j.val := by omega
      have hl : j.val-s.length < i.val-s.length ↔ j.val < i.val := by omega
      simp [he,hl,w,hi,hj]
  refine ⟨fun i => t (e i)+(w i:ℝ),?_⟩
  intro i j
  rw [balance,Int.cast_sub,Int.cast_add]
  have h := ht (e i) (e j)
  linarith only [h]

end A023393Fast

namespace A023393Trace
open A023393Cycles A023393Orders A023393Fast

def decode (s : String) : List ℕ := s.toList.map fun c => c.toNat-65

theorem endpoint_self_at_end {ι : Type} (a v : ι) (l : List ι) :
    endpoint a (l++[v])=v := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih =>
    exact ih z

def cutOK {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Bool
  | [] => false
  | a::qs =>
    if h : 0<p.length then
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      decide (0 < walkCost (orderedW W C p) (f a) (qs.map f++[f a]))
    else false

theorem cutOK_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {path : List ℕ} (hc : cutOK W C p path = true) : ¬ Good W C p := by
  cases path with
  | nil => simp [cutOK] at hc
  | cons a qs =>
    by_cases h : 0<p.length
    · simp only [cutOK,dif_pos h,decide_eq_true_eq] at hc
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      exact reject_if_walk_pos (orderedW W C p) (f a) (qs.map f++[f a])
        (endpoint_self_at_end _ _ _) hc
    · simp [cutOK,h] at hc

def cutTail {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Option (List ℕ)
  | [] => none
  | n::bs =>
    if cutOK W C p (bs.take n) then some (bs.drop n) else none

theorem cutTail_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {bs rest : List ℕ} (hc : cutTail W C p bs = some rest) : ¬ Good W C p := by
  cases bs with
  | nil => simp [cutTail] at hc
  | cons n bs =>
    cases hk : cutOK W C p (bs.take n) with
    | false => simp [cutTail,hk] at hc
    | true => exact cutOK_sound hk

def replay {ι : Type} [BEq ι] (W : ι → ι → ℤ) (C : ℤ) (a : ι) :
    List ι → List ι → List ℕ → Option (List ℕ)
  | [], p, bs => cutTail W C (a::p) bs
  | _::_, _, [] => none
  | x::xs, p, n::bs =>
    if n=0 then
      ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups.foldlM
        (fun tail q => replay W C a xs q tail) bs
    else cutTail W C (a::p) (n::bs)

theorem has_foldlM_some {α σ : Type} (f : σ → α → Option σ) (l : List α)
    (s out : σ) (x : α) (hm : x ∈ l) (hc : l.foldlM f s = some out) :
    ∃ a b, f a x = some b := by
  induction l generalizing s with
  | nil => simp at hm
  | cons y l ih =>
    rw [List.foldlM_cons] at hc
    cases h : f s y with
    | none => simp [h] at hc
    | some t =>
      rcases List.mem_cons.mp hm with he | hm
      · exact ⟨s,t,he.symm ▸ h⟩
      · apply ih t hm
        rw [h] at hc
        exact hc

theorem replay_sound {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι)
    (todo p l : List ι) (hp : p.Sublist l) (hP : (p++todo).Perm l)
    (bs out : List ℕ) (hc : replay W C a todo p bs = some out) :
    ¬ Good W C (a::l) := by
  induction todo generalizing p l bs out with
  | nil =>
    intro hg
    exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)
  | cons x todo ih =>
    cases bs with
    | nil => simp [replay] at hc
    | cons n bs =>
      by_cases h : n=0
      · simp only [replay,if_pos h] at hc
        have hcnt : p.count x < l.count x := by
          rw [← hP.count_eq x,List.count_append,List.count_cons_self]
          omega
        obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
        let q := p.insertIdx idx x
        have he : (q++todo).Perm l := by
          have hq := (List.perm_insertIdx x p hi).append_right todo
          exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
        have hq : q ∈ ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
        obtain ⟨in0,out0,hcert⟩ := has_foldlM_some _ _ _ _ _ hq hc
        exact ih q l hs he in0 out0 hcert
      · simp only [replay,if_neg h] at hc
        intro hg
        exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)

end A023393Trace

namespace A023393Trace
open A023393Orders
def Part {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) : Prop :=
  ∀ l, p.Sublist l → (p++todo).Perm l → ¬ Good W C (a::l)

def children {ι : Type} [BEq ι] (p : List ι) (x : ι) : List (List ι) :=
  ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups

theorem part_from_replay {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) (bs : List ℕ)
    (hc : replay W C a todo p bs = some []) : Part W C a todo p := by
  intro l hs he
  exact replay_sound W C a todo p l hs he bs [] hc

theorem part_branch {ι : Type} [BEq ι] [LawfulBEq ι]
    {W : ι → ι → ℤ} {C : ℤ} {a : ι} {x : ι} {todo p : List ι} (qs : List (List ι))
    (hout : children p x = qs)
    (hh : ∀ q ∈ qs, Part W C a todo q) : Part W C a (x::todo) p := by
  intro l hp hP
  have hcnt : p.count x < l.count x := by
    rw [← hP.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
  let q := p.insertIdx idx x
  have he : (q++todo).Perm l := by
    have hq := (List.perm_insertIdx x p hi).append_right todo
    exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
  have hq : q ∈ children p x :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  rw [hout] at hq
  exact hh q hq l hs he

theorem anchored_part_excludes {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo l : List ι)
    (ht : (a::todo).Perm l) (hc : Part W C a todo []) : ¬ Good W C l := by
  intro hg
  have ha : a ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
  have hh : Good W C (a::(q++p)) := A023393Fast.good_rotate W C p (a::q) hg
  have hg' : (a::todo).Perm (a::(q++p)) := ht.trans List.perm_append_comm
  exact hc (q++p) (List.nil_sublist _) hg'.cons_inv hh

end A023393Trace



namespace A023393Trace

theorem split_last_occurrence {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    ∃ p q : List α, l = p ++ x::q ∧ x ∉ q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases h' : x ∈ l
    · obtain ⟨p,q,hp,hq⟩ := ih h'
      exact ⟨a::p,q,by simp only [List.cons_append,hp],hq⟩
    · have he := (List.mem_cons.mp h).resolve_right h'
      subst a
      exact ⟨[],l,rfl,h'⟩

/-- The uniquely tagged H (one may tag it independently of its weight row)
can be placed directly in the first gap of the unlabelled outer O seed,
after a cyclic rotation. The omitted interior points are still free. -/
theorem anchored_outer_seed {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (W : α → α → ℤ) (C : ℤ) (o h : α) (m : ℕ) (rest l : List α)
    (hne : o ≠ h) (ht : (o :: (h :: List.replicate m o) ++ rest).Perm l)
    (hs : Part W C o rest (h :: List.replicate m o)) : ¬ A023393Orders.Good W C l := by
  intro hg
  have hMem : h ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hMem
  have h0 : A023393Orders.Good W C (h :: (v++u)) :=
    A023393Fast.good_rotate W C u (h::v) hg
  have p0 : (o :: (h :: List.replicate m o) ++ rest).Perm (h :: (v++u)) :=
    ht.trans List.perm_append_comm
  have ho : o ∈ v++u := (List.mem_cons.mp (p0.mem_iff.mp (by simp))).resolve_left hne
  obtain ⟨p,q,hpq,hq⟩ := split_last_occurrence ho
  rw [hpq] at h0 p0
  have hn : m+1 ≤ (o :: (h :: List.replicate m o) ++ rest).count o := by
    simp only [List.cons_append,List.count_cons_self,List.count_cons_of_ne hne.symm,List.count_append,
      List.count_replicate_self]
    omega
  have hcnt := p0.count_eq o
  have hRight : (h :: (p ++ (o::q))).count o = p.count o + 1 := by
    simp only [List.count_cons_of_ne hne.symm,List.count_append,List.count_cons_self,
      List.count_eq_zero_of_not_mem hq,Nat.zero_add]
  rw [hRight] at hcnt
  have hp : m ≤ p.count o := by omega
  change A023393Orders.Good W C ((h::p)++(o::q)) at h0
  change (o :: (h :: List.replicate m o) ++ rest).Perm ((h::p)++(o::q)) at p0
  have h1 : A023393Orders.Good W C (o :: (q++(h::p))) :=
    A023393Fast.good_rotate W C (h::p) (o::q) h0
  have p1 : (o :: (h :: List.replicate m o) ++ rest).Perm (o::(q++(h::p))) :=
    p0.trans List.perm_append_comm
  have p2 : (List.replicate m o).Sublist p := List.replicate_sublist_iff.mpr hp
  have sub : (h :: List.replicate m o).Sublist (q++(h::p)) :=
    (p2.cons_cons h).trans (List.sublist_append_right _ _)
  exact hs (q++(h::p)) sub p1.cons_inv h1

theorem part_todo_transport {α : Type}
    {W : α → α → ℤ} {C : ℤ} {a : α} {p todo todo' : List α}
    (hp : todo.Perm todo') (h : Part W C a todo' p) : Part W C a todo p := by
  intro l hl hc
  exact h l hl ((hp.append_left p).symm.trans hc)

#print axioms A023393Trace.anchored_outer_seed
#print axioms A023393Trace.part_todo_transport
end A023393Trace


namespace A023393GapCert
open A023393Trace A023393Orders

inductive Node
  | cut (path : List Nat)
  | split (x : Nat) (cuts : List (List Nat)) (kids : List (Nat × Node))

def liftInsert (idx old : Nat) : Nat := if old < idx then old else old+1

def expandPath (idx : Nat) (path : List Nat) : List Nat :=
  idx :: path.map (liftInsert idx)

def localCut (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) (p : List Nat)
    (x i : Nat) (path : List Nat) : Bool :=
  cutOK W C (a::p.insertIdx i x) (expandPath (i+1) path)

def check (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → Node → Bool
  | 0,_,_,_ => false
  | _+1,p,_,.cut path => cutOK W C (a::p) path
  | f+1,p,todo,.split x cuts kids =>
    todo.contains x &&
      (List.range (p.length+1)).all (fun i =>
        cuts.any (localCut W C a p x i) ||
          match (kids.find? fun kv => kv.1 == i) with
          | none => false
          | some kv => check W C a f (p.insertIdx i x) (todo.erase x) kv.2)

theorem part_all_inserts {W : ℕ → ℕ → ℤ} {C : ℤ} {a x : Nat} {p todo : List Nat}
    (h : ∀ i, i ≤ p.length → Part W C a todo (p.insertIdx i x)) :
    Part W C a (x::todo) p := by
  intro l hs he
  have hcnt : p.count x < l.count x := by
    rw [← he.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨i,hi,hsub⟩ := A023393Orders.exists_insert_sublist hs x hcnt
  have hq := (List.perm_insertIdx x p hi).append_right todo
  have hperm : ((p.insertIdx i x)++todo).Perm l :=
    hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans he)
  exact h i hi l hsub hperm

theorem check_sound (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (N : Node)
    (h : check W C a fuel p todo N = true) : Part W C a todo p := by
  induction fuel generalizing p todo N with
  | zero => simp [check] at h
  | succ f ih =>
    cases N with
    | cut path =>
      intro l hp _ hg
      have qc : cutOK W C (a::p) path = true := by simpa only [check] using h
      exact (cutOK_sound qc) (A023393Orders.good_sublist W C (hp.cons_cons a) hg)
    | split x cuts kids =>
      simp only [check,Bool.and_eq_true] at h
      have hx : x ∈ todo := List.contains_iff_mem.mp h.1
      have hperm : todo.Perm (x::todo.erase x) := List.perm_cons_erase hx
      apply A023393Trace.part_todo_transport hperm
      apply part_all_inserts
      intro i hi
      have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      rcases Bool.or_eq_true_iff.mp hv with ht | hu
      · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
        have hcut : ¬ A023393Orders.Good W C (a::p.insertIdx i x) := cutOK_sound hpath
        intro l hP _ hGood
        exact hcut (A023393Orders.good_sublist W C (hP.cons_cons a) hGood)
      · split at hu
        · simp at hu
        · exact ih _ _ _ hu

#print axioms A023393GapCert.check_sound
end A023393GapCert


namespace A023393GapCert

def layerCheck (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (p todo : List Nat) (x : Nat) (cuts : List (List Nat)) (live : List Nat) : Bool :=
  todo.contains x &&
    (List.range (p.length+1)).all (fun i =>
      live.contains i || cuts.any (localCut W C a p x i))

theorem layer_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) (p todo : List Nat)
    (x : Nat) (cuts : List (List Nat)) (live : List Nat)
    (h : layerCheck W C a p todo x cuts live = true)
    (hp : ∀ i ∈ live, A023393Trace.Part W C a (todo.erase x) (p.insertIdx i x)) :
    A023393Trace.Part W C a todo p := by
  simp only [layerCheck,Bool.and_eq_true] at h
  have hx : x ∈ todo := List.contains_iff_mem.mp h.1
  apply A023393Trace.part_todo_transport (List.perm_cons_erase hx)
  apply part_all_inserts
  intro i hi
  have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases Bool.or_eq_true_iff.mp hv with ht | ht
  · exact hp i (List.contains_iff_mem.mp ht)
  · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
    have hn : ¬ A023393Orders.Good W C (a::p.insertIdx i x) :=
      A023393Trace.cutOK_sound hpath
    intro l hl _ hg
    exact hn (A023393Orders.good_sublist W C (hl.cons_cons a) hg)

end A023393GapCert


namespace A023393WideReplay
open A023393Orders A023393Trace
def matrix : List (List ℤ) := [[127850,0,0,17882,17882,17882,64063,98512],[0,0,445880,0,0,0,0,0],[0,445880,0,209370,208104,187556,179549,0],[17882,0,209370,0,213787,209544,207880,175757],[17882,0,208104,213787,0,209336,207690,175757],[17882,0,187556,209544,209336,0,204477,175757],[64063,0,179549,207880,207690,204477,0,176745],[98512,0,0,175757,175757,175757,176745,0]]
def W (i j : Nat) : ℤ := (matrix.getD i []).getD j 0

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p0 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,3,0,0,4,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 6 [[1,2,4,5,7,8,9,0],[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6]] [(8, (.split 5 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[9,10,0,1,3,6]] [])),(9, (.split 5 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[7,8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [(7, (.split 2 [[3,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p1 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,3,0,0,0,4,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,4,5,6,8,9,0],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,8,9,0,1,2,4,5,6],[8,9,0,1,2,4,5,6,7]] [(5, (.split 6 [[1,3,6,8,9,10,0],[3,4,5,7,9,0,1],[6,8,9,0,1,3],[8,9,0,1,3,6],[10,0,1,3,6,8]] [(10, (.split 2 [[3,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))])),(8, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] [])),(9, (.split 6 [[1,2,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,2,4,5],[10,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p2 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,3,0,0,0,0,4,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,4,5,6,7,8],[3,4,5,6,7,0,1],[5,6,7,9,0,1,3],[8,1,2,4,5,6,7]] [(5, (.split 6 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[8,10,0,1,3,6],[9,1,2,4,5,7,8]] [])),(6, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p3 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,3,0,0,0,0,0,4] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[3,4,5,6,7,0,1],[5,6,7,8,0,1,3],[9,1,2,4,5,6,7],[1,2,4,5,6,7,8,9]] [(5, (.split 6 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [])),(6, (.split 6 [[1,2,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,2,4,5],[10,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p4 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,3,0,0,0,0,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[1,2,4,5,6,7,8,0],[3,4,5,6,7,0,1],[5,6,7,8,0,1,3]] [5,6,7,8]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact p0
    · exact p1
    · exact p2
    · exact p3

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p5 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,3,0,4,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,7,8,9,0],[4,6,7,8,9,0,1],[6,7,8,0,1,2,3,4],[8,9,0,1,2,3,4,6]] [(8, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] [])),(9, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p6 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,3,0,0,4,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,6,8,9,0],[4,5,6,8,9,0,1],[7,8,9,0,1,2,3,4],[8,9,0,1,2,3,5,6,7]] [(8, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] [])),(9, (.split 6 [[1,2,3,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p7 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,3,0,0,0,4,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,6,7,8],[4,5,6,7,9,0,1],[5,6,7,9,0,1,2,3,4],[8,1,2,3,5,6,7]] [(5, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p8 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,3,0,0,0,0,4] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[4,5,6,7,8,0,1],[5,6,7,8,0,1,2,3,4],[9,1,2,3,5,6,7],[1,2,3,5,6,7,8,9]] [(5, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p9 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,0,3,0,0,0,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[1,2,3,5,6,7,8,0],[4,5,6,7,8,0,1],[5,6,7,8,0,1,2,3,4]] [5,6,7,8]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact p5
    · exact p6
    · exact p7
    · exact p8

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p10 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,4,0,0,3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 6 [[1,2,4,5,7,8,9,0],[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6]] [(8, (.split 5 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[9,10,0,1,3,6]] [])),(9, (.split 5 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[7,8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [(7, (.split 2 [[3,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p11 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,4,0,3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,7,8,9,0],[4,6,7,8,9,0,1],[6,7,8,0,1,2,3,4],[8,9,0,1,2,3,4,6]] [(8, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] [])),(9, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p12 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,3,0,4,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,6,8,9,0],[2,3,4,6,8,9,0,1],[5,7,8,9,0,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7]] [(2, (.split 6 [[1,3,6,8,9,10,0],[3,4,5,7,9,0,1],[6,8,9,0,1,3],[8,9,0,1,3,6],[10,0,1,3,6,8]] [(10, (.split 2 [[3,6,8,9,10,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))])),(9, (.split 6 [[1,2,3,4,5,7,10],[2,3,4,5,7,10,1],[5,7,10,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7],[10,1,2,3,4,6,8,9]] [(2, (.split 2 [[3,4,5,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p13 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,3,0,0,4,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,6,7,8],[2,3,4,6,7,9,0,1],[5,6,7,9,0,1,2,3,4],[8,9,0,1,2,3,4,5]] [(2, (.split 6 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[8,10,0,1,3,6],[9,1,2,4,5,7,8]] [])),(3, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p14 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,3,0,0,0,4] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[2,3,4,6,7,8,0,1],[5,6,7,8,0,1,2,3,4],[6,7,8,0,1,2,3,4,5],[9,1,2,3,4,6,7],[1,2,3,4,6,7,8,9]] [(2, (.split 6 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [])),(3, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,4,5,7,10],[2,3,4,5,7,10,1],[5,7,10,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7],[10,1,2,3,4,6,8,9]] [(2, (.split 2 [[3,4,5,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p15 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,0,0,3,0,0,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[1,2,3,4,6,7,8,0],[2,3,4,6,7,8,0,1],[5,6,7,8,0,1,2,3,4],[6,7,8,0,1,2,3,4,5]] [2,3,6,7,8]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact p10
    · exact p11
    · exact p12
    · exact p13
    · exact p14

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p16 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,4,0,0,0,3,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,4,5,6,8,9,0],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,8,9,0,1,2,4,5,6],[8,9,0,1,2,4,5,6,7]] [(5, (.split 6 [[1,3,6,8,9,10,0],[3,4,5,7,9,0,1],[6,8,9,0,1,3],[8,9,0,1,3,6],[10,0,1,3,6,8]] [(10, (.split 2 [[3,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))])),(8, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] [])),(9, (.split 6 [[1,2,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,2,4,5],[10,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p17 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,4,0,0,3,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,6,8,9,0],[4,5,6,8,9,0,1],[7,8,9,0,1,2,3,4],[8,9,0,1,2,3,5,6,7]] [(8, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] [])),(9, (.split 6 [[1,2,3,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p18 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,4,0,3,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,6,8,9,0],[2,3,4,6,8,9,0,1],[5,7,8,9,0,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7]] [(2, (.split 6 [[1,3,6,8,9,10,0],[3,4,5,7,9,0,1],[6,8,9,0,1,3],[8,9,0,1,3,6],[10,0,1,3,6,8]] [(10, (.split 2 [[3,6,8,9,10,11],[6,8,9,0,1,3],[8,9,0,1,3,6],[11,1,3,6,8]] []))])),(9, (.split 6 [[1,2,3,4,5,7,10],[2,3,4,5,7,10,1],[5,7,10,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7],[10,1,2,3,4,6,8,9]] [(2, (.split 2 [[3,4,5,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p19 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,0,3,0,4,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,5,6,8],[2,3,4,5,7,9,0,1],[6,8,9,0,1,2,3,4],[8,1,2,3,4,5,6]] [(2, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] [])),(3, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p20 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,0,3,0,0,4] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 6 [[1,2,3,4,5,6,9],[2,3,4,5,6,9,1],[6,9,1,2,3,4],[9,1,2,3,4,5,6]] [(2, (.split 5 [[1,3,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,3,4,5,6],[10,1,3,4,5,6,7]] [(5, (.split 2 [[3,4,5,6,8,11],[6,8,11,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))])),(3, (.split 5 [[1,2,3,4,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p21 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,0,0,0,3,0,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[1,2,3,4,5,7,8,0],[2,3,4,5,7,8,0,1],[6,7,8,0,1,2,3,4,5],[7,8,0,1,2,3,4,5,6]] [2,3,4,7,8]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact p16
    · exact p17
    · exact p18
    · exact p19
    · exact p20

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p22 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,4,0,0,0,0,3,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,4,5,6,7,8],[3,4,5,6,7,0,1],[5,6,7,9,0,1,3],[8,1,2,4,5,6,7]] [(5, (.split 6 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[8,10,0,1,3,6],[9,1,2,4,5,7,8]] [])),(6, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p23 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,4,0,0,0,3,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,5,6,7,8],[4,5,6,7,9,0,1],[5,6,7,9,0,1,2,3,4],[8,1,2,3,5,6,7]] [(5, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p24 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,4,0,0,3,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,6,7,8],[2,3,4,6,7,9,0,1],[5,6,7,9,0,1,2,3,4],[8,9,0,1,2,3,4,5]] [(2, (.split 6 [[1,2,4,5,7,8,9],[3,4,5,7,8,0,1],[6,7,8,10,0,1,3],[8,10,0,1,3,6],[9,1,2,4,5,7,8]] [])),(3, (.split 6 [[1,2,3,4,6,9],[4,6,7,8,10,0,1],[6,9,1,2,3,4],[9,1,2,3,4,6]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p25 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,0,4,0,3,0] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[1,2,3,4,5,6,8],[2,3,4,5,7,9,0,1],[6,8,9,0,1,2,3,4],[8,1,2,3,4,5,6]] [(2, (.split 6 [[1,2,4,5,6,7,9],[3,4,5,6,8,0,1],[5,6,8,10,0,1,3],[7,9,1,2,4,5],[9,1,2,4,5,6,7]] [])),(3, (.split 6 [[1,2,3,5,6,7,9],[4,5,6,8,10,0,1],[7,9,1,2,3,4],[9,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p26 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,0,0,0,0,3,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[1,2,3,4,5,6,7],[2,3,4,5,6,8,0,1],[7,1,2,3,4,5,6]] [2,3,4,5]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact p22
    · exact p23
    · exact p24
    · exact p25

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p27 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,4,0,0,0,0,0,3] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[3,4,5,6,7,0,1],[5,6,7,8,0,1,3],[9,1,2,4,5,6,7],[1,2,4,5,6,7,8,9]] [(5, (.split 6 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [])),(6, (.split 6 [[1,2,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,2,4,5],[10,1,2,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p28 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,4,0,0,0,0,3] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[4,5,6,7,8,0,1],[5,6,7,8,0,1,2,3,4],[9,1,2,3,5,6,7],[1,2,3,5,6,7,8,9]] [(5, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p29 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,4,0,0,0,3] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 5 [[2,3,4,6,7,8,0,1],[5,6,7,8,0,1,2,3,4],[6,7,8,0,1,2,3,4,5],[9,1,2,3,4,6,7],[1,2,3,4,6,7,8,9]] [(2, (.split 6 [[3,4,5,7,8,0,1],[6,7,8,9,0,1,3],[8,9,0,1,3,6],[10,1,2,4,5,7,8],[1,2,4,5,7,8,9,10]] [])),(3, (.split 6 [[1,2,3,4,6,10],[4,6,7,8,9,0,1],[6,10,1,2,3,4],[10,1,2,3,4,6]] [])),(6, (.split 6 [[1,2,3,4,5,7,10],[2,3,4,5,7,10,1],[5,7,10,1,2,3],[7,8,0,1,2,3,4,5],[9,0,1,2,3,4,5,7],[10,1,2,3,4,6,8,9]] [(2, (.split 2 [[3,4,5,6,8,11],[6,8,9,0,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))]))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p30 : A023393Trace.Part W 1000000 0 [1,2,5,6] [7,0,0,0,0,4,0,0,3] := by
  apply A023393GapCert.check_sound W 1000000 0 7 _ _ (.split 6 [[1,2,3,4,5,6,9],[2,3,4,5,6,9,1],[6,9,1,2,3,4],[9,1,2,3,4,5,6]] [(2, (.split 5 [[1,3,4,5,6,7,10],[3,4,5,6,8,0,1],[5,6,8,9,0,1,3],[7,10,1,3,4,5,6],[10,1,3,4,5,6,7]] [(5, (.split 2 [[3,4,5,6,8,11],[6,8,11,1,3],[8,9,0,1,3,4,5,6],[11,1,3,4,5,6,8]] []))])),(3, (.split 5 [[1,2,3,4,5,6,7,10],[4,5,6,8,9,0,1],[7,10,1,2,3,4],[10,1,2,3,4,5,6,7]] []))])
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p31 : A023393Trace.Part W 1000000 0 [1,2,4,5,6] [7,0,0,0,0,0,0,3] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 4 [[2,3,4,5,6,7,0,1],[8,1,2,3,4,5,6],[1,2,3,4,5,6,7,8]] [2,3,4,5]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact p27
    · exact p28
    · exact p29
    · exact p30

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem p32 : A023393Trace.Part W 1000000 0 [1,2,3,4,5,6] [7,0,0,0,0,0,0] := by
  apply A023393GapCert.layer_sound W 1000000 0 _ _ 3 [[1,2,3,4,5,6,7,0],[2,3,4,5,6,7,0,1]] [2,3,4,5,6,7]
  · decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p4
    · exact p9
    · exact p15
    · exact p21
    · exact p26
    · exact p31

theorem no_order (l : List ℕ) (h : (0::(7::List.replicate 6 0)++[1,2,3,4,5,6]).Perm l) :
    ¬ Good W 1000000 l := by
  exact anchored_outer_seed W 1000000 0 7 6 [1,2,3,4,5,6] l (by decide) h p32

#print axioms A023393WideReplay.p32
#print axioms A023393WideReplay.no_order
end A023393WideReplay
