import Lean

set_option maxHeartbeats 0

namespace TupleOrders

abbrev Template (I : Type u) := I → I → Prop
abbrev Family (I : Type u) := Template I → Prop

def Rel {I : Type u} {T : Type v} (F : Family I) (r : T → T → Prop)
    (x y : I → T) : Prop :=
  ∃ A, F A ∧ ∀ i j, A i j → r (x i) (y j)

def Trans {T : Type u} (r : T → T → Prop) :=
  ∀ ⦃a b c⦄, r a b → r b c → r a c

def Irrefl {T : Type u} (r : T → T → Prop) := ∀ a, ¬ r a a

def Total {T : Type u} (r : T → T → Prop) :=
  ∀ a b, a = b ∨ r a b ∨ r b a

def Comp {I : Type u} (A B : Template I) (i j : I) :=
  ∃ k, A i k ∧ B k j

def Closed {I : Type u} (F : Family I) : Prop :=
  ∀ A B, F A → F B → ∃ C, F C ∧ ∀ i j, C i j → Comp A B i j

theorem closed_trans {I : Type u} {T : Type v} {F : Family I}
    {r : T → T → Prop} (hF : Closed F) (hr : Trans r) :
    Trans (Rel F r) := by
  intro x y z h g
  rcases h with ⟨A, hA, hxy⟩
  rcases g with ⟨B, hB, hyz⟩
  rcases hF A B hA hB with ⟨C, hC, hcomp⟩
  refine ⟨C, hC, ?_⟩
  intro i j edge
  rcases hcomp i j edge with ⟨k, e, f⟩
  exact hr (hxy i k e) (hyz k j f)

inductive Layer (I : Type u)
  | left : I → Layer I
  | middle : I → Layer I
  | right : I → Layer I

def Free {I : Type u} (A B : Template I) : Layer I → Layer I → Prop
  | .left i, .middle j => A i j
  | .middle i, .right j => B i j
  | .left i, .right j => Comp A B i j
  | _, _ => False

theorem free_irrefl {I : Type u} (A B : Template I) : Irrefl (Free A B) := by
  intro x
  cases x <;> simp [Free]

theorem free_trans {I : Type u} (A B : Template I) : Trans (Free A B) := by
  intro x y z e f
  cases x <;> cases y <;> cases z <;> simp only [Free] at * <;> try contradiction
  exact ⟨_, e, f⟩

theorem closed_of_free {I : Type u} {F : Family I}
    (h : ∀ A B, F A → F B → Trans (Rel F (Free A B))) :
    Closed F := by
  intro A B hA hB
  have xy : Rel F (Free A B) Layer.left Layer.middle :=
    ⟨A, hA, fun _ _ e => e⟩
  have yz : Rel F (Free A B) Layer.middle Layer.right :=
    ⟨B, hB, fun _ _ e => e⟩
  exact h A B hA hB xy yz

theorem all_posets_iff {I : Type u} (F : Family I) :
    Closed F ↔
    ∀ (T : Type u) (r : T → T → Prop),
      Irrefl r → Trans r → Trans (Rel F r) := by
  constructor
  · intro h T r _ hr
    exact closed_trans h hr
  · intro h
    apply closed_of_free
    intro A B _ _
    exact h _ _ (free_irrefl A B) (free_trans A B)

def RankedComp {I : Type u} (A B : Template I) (w : I → Nat) (i j : I) :=
  ∃ k l, A i k ∧ w k ≤ w l ∧ B l j

def RankClosed {I : Type u} (F : Family I) (n : Nat) :=
  ∀ (w : I → Nat), (∀ i, w i < n) →
    ∀ A B, F A → F B → ∃ C, F C ∧ ∀ i j, C i j → RankedComp A B w i j

section Rank
variable {I : Type u} {T : Type v}

def countPred (P : I → Prop) [DecidablePred P] : List I → Nat
  | [] => 0
  | i :: L => (if P i then 1 else 0) + countPred P L

theorem count_mono (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) (L : List I) : countPred P L ≤ countPred Q L := by
  induction L with
  | nil => simp [countPred]
  | cons i L ih =>
    by_cases hp : P i
    · have hq := h i hp
      simp [countPred, hp, hq]
      omega
    · by_cases hq : Q i <;> simp [countPred, hp, hq] <;> omega

theorem count_strict (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) {j : I}
    (hn : ¬ P j) (hy : Q j) {L : List I} (hj : j ∈ L) :
    countPred P L < countPred Q L := by
  induction L with
  | nil => simp at hj
  | cons i L ih =>
    rcases List.mem_cons.mp hj with heq | hm
    · subst i
      have h0 := count_mono P Q h L
      simp [countPred, hn, hy]
      omega
    · have h0 := ih hm
      by_cases hp : P i
      · have hq := h i hp
        simp [countPred, hp, hq]
        omega
      · by_cases hq : Q i <;> simp [countPred, hp, hq] <;> omega

theorem count_true (L : List I) :
    countPred (fun (_ : I) => True) L = L.length := by
  induction L with
  | nil => simp [countPred]
  | cons i L ih => simp [countPred, ih, Nat.add_comm]

theorem ranked_trans {F : Family I} {L : List I} (cover : ∀ i, i ∈ L)
    (hF : RankClosed F L.length) {r : T → T → Prop}
    (hi : Irrefl r) (ht : Trans r) (hc : Total r) :
    Trans (Rel F r) := by
  classical
  intro x y z h g
  rcases h with ⟨A, hA, hxy⟩
  rcases g with ⟨B, hB, hyz⟩
  let w : I → Nat := fun k => countPred (fun i => r (y i) (y k)) L
  have wbound (k : I) : w k < L.length := by
    have h := count_strict (fun i => r (y i) (y k)) (fun _ : I => True)
      (fun _ _ => trivial) (hi (y k)) trivial (cover k)
    rw [count_true] at h
    exact h
  have wrank (k l : I) (hkl : w k ≤ w l) : y k = y l ∨ r (y k) (y l) := by
    rcases hc (y k) (y l) with heq | hfwd | hbwd
    · exact Or.inl heq
    · exact Or.inr hfwd
    · have h := count_strict (fun i => r (y i) (y l)) (fun i => r (y i) (y k))
          (fun _ h => ht h hbwd) (hi (y l)) hbwd (cover l)
      change w l < w k at h
      omega
  rcases hF w wbound A B hA hB with ⟨C, hC, hcomp⟩
  refine ⟨C, hC, ?_⟩
  intro i j edge
  rcases hcomp i j edge with ⟨k, l, e, hkl, f⟩
  rcases wrank k l hkl with heq | hlt
  · exact ht (hxy i k e) (heq ▸ hyz l j f)
  · exact ht (ht (hxy i k e) hlt) (hyz l j f)

def lo (P : I → Prop) [DecidablePred P] (w : I → Nat) (cap : Nat) :
    List I → Nat
  | [] => cap
  | k :: L => if P k then min (2 * w k) (lo P w cap L) else lo P w cap L

def hi (P : I → Prop) [DecidablePred P] (w : I → Nat) : List I → Nat
  | [] => 0
  | k :: L => if P k then max (2 * w k + 2) (hi P w L) else hi P w L

private theorem min_lt_or (a b q : Nat) : min a b < q ↔ a < q ∨ b < q := by omega
private theorem lt_max_or (a b q : Nat) : q < max a b ↔ q < a ∨ q < b := by omega

theorem lo_lt (P : I → Prop) [DecidablePred P] (w : I → Nat) (cap q : Nat)
    (L : List I) : lo P w cap L < q ↔ cap < q ∨ ∃ k ∈ L, P k ∧ 2 * w k < q := by
  induction L with
  | nil => simp [lo]
  | cons j L ih =>
    by_cases hj : P j
    · simp only [lo, hj, if_true, min_lt_or, ih, List.mem_cons]
      constructor
      · rintro (h | h | ⟨k, hk, hp, hw⟩)
        · exact Or.inr ⟨j, Or.inl rfl, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hp, hw⟩
      · rintro (h | ⟨k, hk | hk, hp, hw⟩)
        · exact Or.inr (Or.inl h)
        · subst k
          exact Or.inl hw
        · exact Or.inr (Or.inr ⟨k, hk, hp, hw⟩)
    · simp only [lo, hj, if_false, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hp, hw⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hp, hw⟩
      · rintro (h | ⟨k, hk | hk, hp, hw⟩)
        · exact Or.inl h
        · subst k
          contradiction
        · exact Or.inr ⟨k, hk, hp, hw⟩

theorem lt_hi (P : I → Prop) [DecidablePred P] (w : I → Nat) (q : Nat)
    (L : List I) : q < hi P w L ↔ ∃ k ∈ L, P k ∧ q < 2 * w k + 2 := by
  induction L with
  | nil => simp [hi]
  | cons j L ih =>
    by_cases hj : P j
    · simp only [hi, hj, if_true, lt_max_or, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hp, hw⟩)
        · exact ⟨j, Or.inl rfl, hj, h⟩
        · exact ⟨k, Or.inr hk, hp, hw⟩
      · rintro ⟨k, hk | hk, hp, hw⟩
        · subst k
          exact Or.inl hw
        · exact Or.inr ⟨k, hk, hp, hw⟩
    · simp only [hi, hj, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨k, hk, hp, hw⟩
        exact ⟨k, Or.inr hk, hp, hw⟩
      · rintro ⟨k, hk | hk, hp, hw⟩
        · subst k
          contradiction
        · exact ⟨k, hk, hp, hw⟩

theorem exact_gap {L : List I} (cover : ∀ i, i ∈ L)
    (A B : Template I) (w : I → Nat) (n : Nat) (bound : ∀ i, w i < n) (i j : I) :
    letI : DecidablePred (A i) := fun _ => Classical.propDecidable _
    letI : DecidablePred (fun k => B k j) := fun _ => Classical.propDecidable _
    lo (A i) w (2 * n) L < hi (fun k => B k j) w L ↔ RankedComp A B w i j := by
  classical
  rw [lt_hi]
  constructor
  · rintro ⟨l, hl, hf, hg⟩
    rw [lo_lt] at hg
    rcases hg with hm | ⟨k, hk, he, hj⟩
    · have := bound l
      omega
    · exact ⟨k, l, he, by omega, hf⟩
  · rintro ⟨k, l, he, hm, hf⟩
    exact ⟨l, cover l, hf, (lo_lt _ _ _ _ _).2 (Or.inr ⟨k, cover k, he, by omega⟩)⟩

theorem rank_closed_of_test {F : Family I} {L : List I} (cover : ∀ i, i ∈ L) (n : Nat)
    (htest : Trans (Rel F (fun a b : Fin (2 * n + 1) => a < b))) :
    RankClosed F n := by
  classical
  intro w bound A B hA hB
  let X (i : I) := lo (A i) w (2 * n) L
  let Z (j : I) := hi (fun k => B k j) w L
  have bx (i : I) : X i < 2 * n + 1 := (lo_lt _ _ _ _ _).2 (Or.inl (by omega))
  have bz (j : I) : Z j < 2 * n + 1 := by
    apply Classical.byContradiction
    intro h
    have h0 : 2*n < Z j := by omega
    rcases (lt_hi _ _ _ _).1 h0 with ⟨k, _, _, hk⟩
    have := bound k
    omega
  let x (i : I) : Fin (2 * n + 1) := ⟨X i, bx i⟩
  let z (j : I) : Fin (2 * n + 1) := ⟨Z j, bz j⟩
  let y (k : I) : Fin (2 * n + 1) := ⟨2 * w k + 1, by have := bound k; omega⟩
  have hxy : Rel F (fun a b : Fin (2 * n + 1) => a < b) x y := by
    refine ⟨A, hA, ?_⟩
    intro i k e
    change X i < 2 * w k + 1
    exact (lo_lt _ _ _ _ _).2 (Or.inr ⟨k, cover k, e, by omega⟩)
  have hyz : Rel F (fun a b : Fin (2 * n + 1) => a < b) y z := by
    refine ⟨B, hB, ?_⟩
    intro k j e
    change 2 * w k + 1 < Z j
    exact (lt_hi _ _ _ _).2 ⟨k, cover k, e, by omega⟩
  rcases htest hxy hyz with ⟨C, hC, hxz⟩
  refine ⟨C, hC, ?_⟩
  intro i j e
  exact (exact_gap cover A B w n bound i j).1 (hxz i j e)

theorem chain_test_iff {F : Family I} {L : List I} (cover : ∀ i, i ∈ L) :
    RankClosed F L.length ↔ Trans (Rel F (fun a b : Fin (2 * L.length + 1) => a < b)) := by
  constructor
  · intro h
    apply ranked_trans cover h
    · intro i
      exact Nat.lt_irrefl i.val
    · intro a b c
      exact Nat.lt_trans
    · intro a b
      rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr (Or.inr hgt)
  · exact rank_closed_of_test cover L.length

end Rank

section Strictness

def Strict {T : Type u} (r : T → T → Prop) := Irrefl r ∧ Trans r

def HasEdges {I : Type u} (F : Family I) := ∀ A, F A → ∃ i j, A i j

def stack {I : Type u} (n : Nat) (w : I → Nat) (t : Nat) (i : I) : Nat :=
  if t = 0 ∨ n ≤ t then n-1
  else if w i < t then w i else n-1+w i

theorem stack_step {I : Type u} {n t : Nat} {w : I → Nat} {i j : I}
    (ht : t < n) (bi : w i < n) (bj : w j < n) (wij : w i < w j) :
    stack n w t i < stack n w (t+1) j := by
  simp only [stack]
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem test_forces_irrefl {I : Type u} {T : Type v} {F : Family I}
    {L : List I} (cover : ∀ i, i ∈ L) (hn : HasEdges F)
    (htest : Trans (Rel F (fun a b : Fin (2*L.length+1) => a < b)))
    {r : T → T → Prop} (hi : Irrefl r) (ht : Trans r) :
    Irrefl (Rel F r) := by
  classical
  intro x hx
  rcases hx with ⟨A, hA, hxx⟩
  rcases hn A hA with ⟨i, _, _⟩
  have npos := List.length_pos_of_mem (cover i)
  let w : I → Nat := fun i => countPred (fun j => r (x j) (x i)) L
  have wb (i : I) : w i < L.length := by
    have h := count_strict (fun j => r (x j) (x i)) (fun _ : I => True)
      (fun _ _ => trivial) (hi (x i)) trivial (cover i)
    rw [count_true] at h
    exact h
  have ws {i j : I} (e : A i j) : w i < w j :=
    count_strict (fun k => r (x k) (x i)) (fun k => r (x k) (x j))
      (fun _ h => ht h (hxx _ _ e)) (hi (x i)) (hxx _ _ e) (cover i)
  let v (t : Nat) (i : I) : Fin (2*L.length+1) :=
    ⟨stack L.length w t i, by
      have := wb i
      simp only [stack]
      split <;> (try split) <;> omega⟩
  have step (t : Nat) (h : t < L.length) :
      Rel F (fun a b : Fin (2*L.length+1) => a < b) (v t) (v (t+1)) := by
    refine ⟨A, hA, ?_⟩
    intro j k e
    exact stack_step h (wb j) (wb k) (ws e)
  have climb (t : Nat) (h : t < L.length) :
      Rel F (fun a b : Fin (2*L.length+1) => a < b) (v 0) (v (t+1)) := by
    induction t with
    | zero => exact step 0 h
    | succ t ih => exact htest (ih (by omega)) (step (t+1) h)
  have walk := climb (L.length-1) (by omega)
  have hv : v ((L.length-1)+1) = v 0 := by
    funext i
    apply Fin.ext
    change stack L.length w ((L.length-1)+1) i = stack L.length w 0 i
    have heq : (L.length-1)+1 = L.length := by omega
    simp [stack, heq]
  rw [hv] at walk
  rcases walk with ⟨C, hC, hvv⟩
  rcases hn C hC with ⟨a, b, hc⟩
  have hh := hvv a b hc
  change stack L.length w 0 a < stack L.length w 0 b at hh
  simp [stack] at hh

theorem strict_chain_iff {I : Type u} {F : Family I} {L : List I}
    (cover : ∀ i, i ∈ L) :
    Strict (Rel F (fun a b : Fin (2*L.length+1) => a < b)) ↔
    RankClosed F L.length ∧ HasEdges F := by
  constructor
  · intro h
    refine ⟨(chain_test_iff cover).2 h.2, ?_⟩
    intro A hA
    apply Classical.byContradiction
    intro bad
    let x (_ : I) : Fin (2*L.length+1) := ⟨0, by omega⟩
    exact h.1 x ⟨A, hA, fun i j e => False.elim (bad ⟨i,j,e⟩)⟩
  · rintro ⟨hF,hE⟩
    have ht := (chain_test_iff cover).1 hF
    exact ⟨test_forces_irrefl cover hE ht (fun _ => Nat.lt_irrefl _) (by intro a b c; exact Nat.lt_trans), ht⟩

theorem strict_all_posets_iff {I : Type u} {F : Family I} {L : List I}
    (cover : ∀ i, i ∈ L) :
    Closed F ∧ HasEdges F ↔
    ∀ (T : Type u) (r : T → T → Prop), Strict r → Strict (Rel F r) := by
  constructor
  · rintro ⟨hF,hE⟩ T r hr
    have htest : Trans (Rel F (fun a b : Fin (2*L.length+1) => a < b)) :=
      closed_trans hF (by intro a b c; exact Nat.lt_trans)
    exact ⟨test_forces_irrefl cover hE htest hr.1 hr.2, closed_trans hF hr.2⟩
  · intro h
    refine ⟨(all_posets_iff F).2 (fun T r hi ht => (h _ _ ⟨hi,ht⟩).2), ?_⟩
    intro A hA
    apply Classical.byContradiction
    intro bad
    let x (_ : I) : PUnit.{u+1} := PUnit.unit
    have hfalse : Strict (fun (_ _ : PUnit.{u+1}) => False) := by
      constructor
      · intro i h; exact h
      · intro a b c h _; exact h
    have he := h PUnit _ hfalse
    exact he.1 x ⟨A, hA, fun i j e => bad ⟨i,j,e⟩⟩

end Strictness
namespace Sharp
structure Perm (I : Type u) where
  to : I → I
  inv : I → I
  inv_to : ∀ i, inv (to i) = i
  to_inv : ∀ i, to (inv i) = i

def Perm.follow {I : Type u} (p q : Perm I) : Perm I :=
  ⟨fun i => q.to (p.to i), fun i => p.inv (q.inv i),
    fun i => by rw [q.inv_to, p.inv_to],
    fun i => by rw [p.to_inv, q.to_inv]⟩

def swap {I : Type u} [DecidableEq I] (a b i : I) : I :=
  if i = a then b else if i = b then a else i

theorem swap_swap {I : Type u} [DecidableEq I] (a b i : I) :
    swap a b (swap a b i) = i := by
  by_cases h : a = b
  · subst b
    by_cases ha : i = a <;> simp [swap, ha]
  · by_cases ha : i = a
    · subst i
      simp [swap, Ne.symm h]
    · by_cases hb : i = b <;> simp [swap, ha, hb]

def swapPerm {I : Type u} [DecidableEq I] (a b : I) : Perm I :=
  ⟨swap a b, swap a b, swap_swap a b, swap_swap a b⟩

def Match {I : Type u} {T : Type v} (r : T → T → Prop) (x y : I → T) :=
  ∃ p : Perm I, (∃ i, p.to i ≠ i) ∧ ∀ i, r (x i) (y (p.to i))

def MatchFamily {I : Type u} : Family I :=
  fun A => ∃ p : Perm I, (∃ i, p.to i ≠ i) ∧ ∀ i j, A i j ↔ j = p.to i

theorem match_lift {I : Type u} {T : Type v} (r : T → T → Prop) (x y : I → T) :
    Match r x y ↔ Rel MatchFamily r x y := by
  constructor
  · rintro ⟨p, hp, hm⟩
    exact ⟨fun i j => j=p.to i, ⟨p,hp,fun _ _ => Iff.rfl⟩,
      fun i j e => e.symm ▸ hm i⟩
  · rintro ⟨A, ⟨p, hp, hA⟩, hm⟩
    exact ⟨p, hp, fun i => hm i (p.to i) ((hA _ _).2 rfl)⟩

theorem fin_inj_bound {n m : Nat} {f : Fin n → Fin m} (h : Function.Injective f) :
    n ≤ m := by
  have h0 : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.2
    have hdom : (List.finRange n).Nodup := List.nodup_finRange n
    exact List.Pairwise.imp (fun hn eq => hn (h eq)) hdom
  have h1 := h0.length_le_of_subset (l₂ := List.finRange m) (fun {i} _ => List.mem_finRange i)
  simpa using h1

theorem packed_intervals {n K : Nat} (x z : Fin n → Fin K)
    (hgap : ∀ i, (x i).val+1 < (z i).val)
    (hdis : ∀ i j, i ≠ j → ¬ (x i < z j ∧ x j < z i)) (hn : 0 < n) :
    2*n+1 ≤ K := by
  let index (a : Fin (2*n)) : Fin n := ⟨a.val/2, by have := a.isLt; omega⟩
  let value (a : Fin (2*n)) : Fin (K-1) :=
    ⟨(x (index a)).val + a.val%2, by
      have hg := hgap (index a)
      have hz := (z (index a)).isLt
      omega⟩
  have inj : Function.Injective value := by
    intro a b heq
    have he : (x (index a)).val + a.val%2 = (x (index b)).val + b.val%2 :=
      congrArg Fin.val heq
    have hi : index a = index b := by
      apply Classical.byContradiction
      intro hn
      apply hdis _ _ hn
      have hga := hgap (index a)
      have hgb := hgap (index b)
      constructor
      · change (x (index a)).val < (z (index b)).val
        omega
      · change (x (index b)).val < (z (index a)).val
        omega
    rw [hi] at he
    have hidx : a.val/2 = b.val/2 := congrArg Fin.val hi
    apply Fin.ext
    omega
  have hb := fin_inj_bound inj
  omega

theorem match_trans_small {n K : Nat} (hk : K ≤ 2*n) :
    Trans (Match (fun a b : Fin K => a < b) (I:=Fin n)) := by
  intro x y z h g
  rcases h with ⟨p, hp, hxy⟩
  rcases g with ⟨q, hq, hyz⟩
  let s := p.follow q
  have hxs (i : Fin n) : x i < z (s.to i) := Nat.lt_trans (hxy i) (hyz (p.to i))
  by_cases hs : ∃ i, s.to i ≠ i
  · exact ⟨s, hs, hxs⟩
  have ident (i : Fin n) : s.to i = i := Classical.byContradiction (fun h => hs ⟨i,h⟩)
  have hgap (i : Fin n) : (x i).val+1 < (z i).val := by
    have h1 := hxy i
    have h2 : y (p.to i) < z (s.to i) := hyz (p.to i)
    rw [ident i] at h2
    change (x i).val < (y (p.to i)).val at h1
    change (y (p.to i)).val < (z i).val at h2
    omega
  by_cases hcross : ∃ i j, i ≠ j ∧ x i < z j ∧ x j < z i
  · rcases hcross with ⟨i,j,hne,hij,hji⟩
    refine ⟨swapPerm i j, ⟨i, ?_⟩, ?_⟩
    · simpa [swapPerm, swap] using Ne.symm hne
    · intro a
      by_cases ha : a = i
      · subst a
        simpa [swapPerm, swap] using hij
      · by_cases hb : a = j
        · subst a
          simpa [swapPerm, swap, Ne.symm hne] using hji
        · simp [swapPerm, swap, ha, hb]
          simpa [ident] using hxs a
  · have hdis : ∀ i j, i ≠ j → ¬(x i < z j ∧ x j < z i) :=
      fun i j hne hab => hcross ⟨i,j,hne,hab⟩
    rcases hp with ⟨i,_⟩
    have hcount := packed_intervals x z hgap hdis (by have := i.isLt; omega)
    omega

theorem perm_increasing_id {n : Nat} (p : Perm (Fin n))
    (h : ∀ i, i.val ≤ (p.to i).val) : ∀ i, p.to i = i := by
  have key : ∀ (j : Nat) (hj : j<n), (p.inv ⟨j,hj⟩).val = j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      let v : Fin n := ⟨j,hj⟩
      have h0 := h (p.inv v)
      rw [p.to_inv] at h0
      change (p.inv v).val ≤ j at h0
      apply Classical.byContradiction
      intro hn
      have hsmall : (p.inv v).val < j := by simpa [v] using Nat.lt_of_le_of_ne h0 hn
      have hfix : p.inv (p.inv v) = p.inv v :=
        Fin.ext (ih _ hsmall (p.inv v).isLt)
      have he := congrArg p.to hfix
      simp only [p.to_inv] at he
      simp [v, he] at hn
  intro i
  exact Fin.ext (by simpa [p.inv_to] using (key (p.to i).val (p.to i).isLt).symm)

theorem match_sharp {n : Nat} (hn : 2 ≤ n) :
    ¬ Trans (Match (fun a b : Fin (2*n+1) => a < b) (I:=Fin n)) := by
  intro ht
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hh := congrArg Fin.val h
    change 0=1 at hh
    contradiction
  let p := swapPerm i0 i1
  have pnon : ∃ i, p.to i ≠ i := ⟨i0, by simpa [p, swapPerm, swap] using Ne.symm hne⟩
  let x (i : Fin n) : Fin (2*n+1) := ⟨2*i.val, by have := i.isLt; omega⟩
  let z (i : Fin n) : Fin (2*n+1) := ⟨2*i.val+2, by have := i.isLt; omega⟩
  let y (i : Fin n) : Fin (2*n+1) := ⟨2*(p.inv i).val+1, by have := (p.inv i).isLt; omega⟩
  have hxy : Match (fun a b : Fin (2*n+1) => a < b) x y := by
    refine ⟨p,pnon,fun i => ?_⟩
    change 2*i.val < 2*(p.inv (p.to i)).val+1
    rw [p.inv_to]
    omega
  have hyz : Match (fun a b : Fin (2*n+1) => a < b) y z := by
    refine ⟨p,pnon,fun i => ?_⟩
    change 2*(p.inv i).val+1 < 2*(p.to i).val+2
    change 2*(p.to i).val+1 < 2*(p.to i).val+2
    omega
  rcases ht hxy hyz with ⟨q, hnon, hq⟩
  have hmono (i : Fin n) : i.val ≤ (q.to i).val := by
    have h := hq i
    change 2*i.val < 2*(q.to i).val+2 at h
    omega
  rcases hnon with ⟨i,hbad⟩
  exact hbad (perm_increasing_id q hmono i)

theorem match_irrefl {n : Nat} {T : Type v} {r : T → T → Prop}
    (hr : Strict r) : Irrefl (Match r (I:=Fin n)) := by
  classical
  intro x h
  rcases h with ⟨p,⟨i,_⟩,h⟩
  let L := List.finRange n
  let w (j : Fin n) := countPred (fun k => r (x k) (x j)) L
  have wb (j : Fin n) : w j < n := by
    have hb := count_strict (fun k => r (x k) (x j)) (fun _ : Fin n => True)
      (fun _ _ => trivial) (hr.1 _) trivial (List.mem_finRange j)
    rwa [count_true, List.length_finRange] at hb
  have wi (j : Fin n) : w j < w (p.to j) :=
    count_strict (fun k => r (x k) (x j)) (fun k => r (x k) (x (p.to j)))
      (fun _ e => hr.2 e (h j)) (hr.1 _) (h j) (List.mem_finRange j)
  have grow (t : Nat) : ∃ j, w i + t ≤ w j := by
    induction t with
    | zero => exact ⟨i,by omega⟩
    | succ t ih =>
      rcases ih with ⟨j,hj⟩
      exact ⟨p.to j,by have := wi j; omega⟩
  rcases grow n with ⟨j,hj⟩
  have := wb j
  omega

theorem match_formula_sharp {n : Nat} (hn : 2 ≤ n) :
    (∀ K, K ≤ 2*n →
      Strict (Rel (I:=Fin n) MatchFamily (fun a b : Fin K => a < b))) ∧
    ¬ Strict (Rel (I:=Fin n) MatchFamily (fun a b : Fin (2*n+1) => a < b)) := by
  constructor
  · intro K hK
    constructor
    · intro x hx
      apply match_irrefl (r:=fun a b : Fin K => a < b)
        ⟨(by intro x; exact Nat.lt_irrefl _),(by intro a b c; exact Nat.lt_trans)⟩ x
      exact (match_lift _ _ _).2 hx
    · intro x y z hx hy
      exact (match_lift _ _ _).1
        (match_trans_small hK ((match_lift _ _ _).2 hx) ((match_lift _ _ _).2 hy))
  · intro h
    apply match_sharp hn
    intro x y z hx hy
    exact (match_lift _ _ _).2 (h.2 ((match_lift _ _ _).1 hx) ((match_lift _ _ _).1 hy))

end Sharp

namespace Separation

def R {T : Type u} (r : T → T → Prop) (x y : Bool → T) : Prop :=
  (r (x false) (y false) ∧ r (x true) (y false)) ∨
  (r (x false) (y true) ∧ r (x true) (y false)) ∨
  (r (x false) (y true) ∧ r (x true) (y true))

def F : Family Bool :=
  fun A => A = (fun _ j => j=false) ∨ A = (fun i j => j = !i) ∨ A = (fun _ j => j=true)

theorem lift {T : Type u} (r : T → T → Prop) (x y : Bool → T) :
    R r x y ↔ Rel F r x y := by
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩)
    · refine ⟨_, Or.inl rfl, ?_⟩
      intro i j e
      subst j
      cases i <;> assumption
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      intro i j e
      subst j
      cases i <;> assumption
    · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
      intro i j e
      subst j
      cases i <;> assumption
  · rintro ⟨A,hA,hxy⟩
    rcases hA with h | h | h <;> subst A
    · exact Or.inl ⟨hxy false false rfl,hxy true false rfl⟩
    · exact Or.inr (Or.inl ⟨hxy false true rfl,hxy true false rfl⟩)
    · exact Or.inr (Or.inr ⟨hxy false true rfl,hxy true true rfl⟩)

theorem strict_total {T : Type u} {r : T → T → Prop}
    (hr : Strict r) (hT : Total r) : Strict (R r) := by
  constructor
  · intro x h
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact hr.1 _ a
    · exact hr.1 _ (hr.2 a b)
    · exact hr.1 _ b
  · intro x y z hx hy
    rcases hx with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases hy with ⟨c,d⟩ | ⟨c,d⟩ | ⟨c,d⟩
    · exact Or.inl ⟨hr.2 a c,hr.2 b c⟩
    · exact Or.inr (Or.inr ⟨hr.2 a c,hr.2 b c⟩)
    · exact Or.inr (Or.inr ⟨hr.2 a c,hr.2 b c⟩)
    · exact Or.inl ⟨hr.2 a d,hr.2 b c⟩
    · have a0 := hr.2 a d
      have b0 := hr.2 b c
      rcases hT (z false) (z true) with he | hf | hg
      · exact Or.inl ⟨a0, he.symm ▸ b0⟩
      · exact Or.inr (Or.inr ⟨hr.2 a0 hf,b0⟩)
      · exact Or.inl ⟨a0,hr.2 b0 hg⟩
    · exact Or.inr (Or.inr ⟨hr.2 a d,hr.2 b c⟩)
    · exact Or.inl ⟨hr.2 a d,hr.2 b d⟩
    · exact Or.inl ⟨hr.2 a d,hr.2 b d⟩
    · exact Or.inr (Or.inr ⟨hr.2 a d,hr.2 b d⟩)

def flip (i j : Bool) : Prop := j = !i

theorem fail_poset : ¬ Trans (R (Free flip flip)) := by
  intro ht
  have xy : R (Free flip flip) Layer.left Layer.middle :=
    Or.inr (Or.inl ⟨rfl,rfl⟩)
  have yz : R (Free flip flip) Layer.middle Layer.right :=
    Or.inr (Or.inl ⟨rfl,rfl⟩)
  have bad01 : ¬ Comp flip flip false true := by
    rintro ⟨k,ha,hb⟩
    cases k <;> simp [flip] at *
  have bad10 : ¬ Comp flip flip true false := by
    rintro ⟨k,ha,hb⟩
    cases k <;> simp [flip] at *
  rcases ht xy yz with ⟨_,b⟩ | ⟨a,_⟩ | ⟨a,_⟩
  · exact bad10 b
  · exact bad01 a
  · exact bad01 a

end Separation

namespace Constraints

inductive Path {V : Type u} (W S : V → V → Prop) (i : V) : V → Prop
  | refl : Path W S i i
  | extend {a b : V} : Path W S i a → (W a b ∨ S a b) → Path W S i b

def Positive {V : Type u} (W S : V → V → Prop) (i j : V) :=
  ∃ a b, Path W S i a ∧ S a b ∧ Path W S b j

theorem path_append {V : Type u} {W S : V → V → Prop} {i j k : V}
    (a : Path W S i j) (b : Path W S j k) : Path W S i k := by
  induction b with
  | refl => exact a
  | extend _ e ih => exact Path.extend ih e

theorem positive_extend {V : Type u} {W S : V → V → Prop} {i j k : V}
    (a : Positive W S i j) (e : W j k ∨ S j k) : Positive W S i k := by
  rcases a with ⟨x,y,hx,he,hy⟩
  exact ⟨x,y,hx,he,Path.extend hy e⟩

theorem path_bound {V : Type u} {W S : V → V → Prop} {r : V → Nat}
    (hW : ∀ i j, W i j → r i ≤ r j) (hS : ∀ i j, S i j → r i < r j) {i j : V}
    (p : Path W S i j) : r i ≤ r j := by
  induction p with
  | refl => exact Nat.le_refl _
  | extend _ e ih =>
    rcases e with h | h
    · exact Nat.le_trans ih (hW _ _ h)
    · exact Nat.le_trans ih (Nat.le_of_lt (hS _ _ h))

theorem positive_bound {V : Type u} {W S : V → V → Prop} {r : V → Nat}
    (hW : ∀ i j, W i j → r i ≤ r j) (hS : ∀ i j, S i j → r i < r j) {i j : V}
    (p : Positive W S i j) : r i < r j := by
  rcases p with ⟨x,y,hx,he,hy⟩
  have a := path_bound hW hS hx
  have b := hS _ _ he
  have c := path_bound hW hS hy
  omega

theorem inequalities_iff {V : Type u} (L : List V) (cover : ∀ i, i ∈ L)
    (W S : V → V → Prop) :
    (∃ r : V → Nat, (∀ i, r i < L.length) ∧
      (∀ i j, W i j → r i ≤ r j) ∧ (∀ i j, S i j → r i < r j))
      ↔ Irrefl (Positive W S) := by
  constructor
  · rintro ⟨r,_,hW,hS⟩ i h
    exact Nat.lt_irrefl (r i) (positive_bound hW hS h)
  · intro h
    classical
    let r (i : V) := countPred (fun j => Positive W S j i) L
    refine ⟨r, ?_, ?_, ?_⟩
    · intro i
      have H := count_strict (fun j => Positive W S j i) (fun _ : V => True)
        (fun _ _ => trivial) (h i) trivial (cover i)
      rw [count_true] at H
      exact H
    · intro i j e
      exact count_mono _ _ (fun _ hx => positive_extend hx (Or.inl e)) L
    · intro i j e
      exact count_strict (fun k => Positive W S k i) (fun k => Positive W S k j)
        (fun _ hx => positive_extend hx (Or.inr e)) (h i)
        ⟨i,j,Path.refl,e,Path.refl⟩ (cover i)

def Fit {V : Type u} {I : Type v} (p : V → V → Prop) (F : Family I)
    (W S : (V × I) → (V × I) → Prop) :=
  (∀ a b, p a b → ∃ A, F A ∧ ∀ i j, A i j → S (a,i) (b,j)) ∧
  (∀ a b, ¬p a b → ∀ A, F A → ∃ i j, A i j ∧ W (b,j) (a,i)) ∧
  (∀ a b, a ≠ b → ∃ i, S (a,i) (b,i) ∨ S (b,i) (a,i)) ∧
  Irrefl (Positive W S)

def Embed {V : Type u} {I : Type v} {T : Type w} (p : V → V → Prop) (F : Family I)
    (r : T → T → Prop) :=
  ∃ u : V → I → T, Function.Injective u ∧ ∀ a b, p a b ↔ Rel F r (u a) (u b)

theorem fit_of_embed_chain {V : Type u} {I : Type v} {T : Type w}
    {p : V → V → Prop} {F : Family I} {r : T → T → Prop}
    (hr : Strict r) (hT : Total r) (h : Embed p F r) : ∃ W S, Fit p F W S := by
  classical
  rcases h with ⟨u,hu,he⟩
  let S (a b : V × I) := r (u a.1 a.2) (u b.1 b.2)
  let W (a b : V × I) := u a.1 a.2 = u b.1 b.2 ∨ S a b
  refine ⟨W,S,?_,?_,?_,?_⟩
  · intro a b e
    exact (he a b).1 e
  · intro a b e A hA
    apply Classical.byContradiction
    intro bad
    apply e
    apply (he a b).2
    refine ⟨A,hA,?_⟩
    intro i j edge
    rcases hT (u a i) (u b j) with h_eq | h_fwd | h_back
    · exact False.elim (bad ⟨i,j,edge,Or.inl h_eq.symm⟩)
    · exact h_fwd
    · exact False.elim (bad ⟨i,j,edge,Or.inr h_back⟩)
  · intro a b ne
    apply Classical.byContradiction
    intro bad
    apply ne
    apply hu
    funext i
    rcases hT (u a i) (u b i) with h_eq | h_fwd | h_back
    · exact h_eq
    · exact False.elim (bad ⟨i,Or.inl h_fwd⟩)
    · exact False.elim (bad ⟨i,Or.inr h_back⟩)
  · have hpath {a b : V × I} (path : Path W S a b) :
        u a.1 a.2 = u b.1 b.2 ∨ S a b := by
      induction path with
      | refl => exact Or.inl rfl
      | extend _ e ih =>
        rcases ih with ha | ha <;> rcases e with (hb | hb) | hb <;> simp only [S] at *
        · exact Or.inl (ha.trans hb)
        · exact Or.inr (ha.symm ▸ hb)
        · exact Or.inr (ha.symm ▸ hb)
        · exact Or.inr (hb ▸ ha)
        · exact Or.inr (hr.2 ha hb)
        · exact Or.inr (hr.2 ha hb)
    intro x hx
    rcases hx with ⟨a,b,pa,edge,pb⟩
    have e1 : S x b := by
      rcases hpath pa with ha | ha
      · simpa only [S,←ha] using edge
      · exact hr.2 ha edge
    have e2 : S x x := by
      rcases hpath pb with hb | hb
      · simpa only [S,hb] using e1
      · exact hr.2 e1 hb
    exact hr.1 _ e2

theorem embed_chain_of_fit {V : Type u} {I : Type v}
    {L : List (V × I)} (cover : ∀ i, i ∈ L)
    {p : V → V → Prop} {F : Family I} {W S : (V × I) → (V × I) → Prop}
    (f : Fit p F W S) :
    Embed p F (fun a b : Fin L.length => a < b) := by
  rcases f with ⟨hpos,hneg,hdist,hcyc⟩
  rcases (inequalities_iff L cover W S).2 hcyc with ⟨r,bound,wn,sn⟩
  let u (a : V) (i : I) : Fin L.length := ⟨r (a,i),bound _⟩
  refine ⟨u, ?_, ?_⟩
  · intro a b eq
    apply Classical.byContradiction
    intro ne
    rcases hdist a b ne with ⟨i, hi | hi⟩
    · have h : (u a i).val < (u b i).val := sn _ _ hi
      rw [eq] at h
      exact Nat.lt_irrefl _ h
    · have h : (u b i).val < (u a i).val := sn _ _ hi
      rw [eq] at h
      exact Nat.lt_irrefl _ h
  · intro a b
    constructor
    · intro hb
      rcases hpos a b hb with ⟨A,hA,hs⟩
      exact ⟨A,hA,fun i j e => sn _ _ (hs i j e)⟩
    · rintro ⟨A,hA,hr⟩
      apply Classical.byContradiction
      intro bad
      rcases hneg a b bad A hA with ⟨i,j,e,hw⟩
      exact Nat.not_lt_of_ge (wn _ _ hw) (hr i j e)

theorem embedding_test_iff {V : Type u} {I : Type v}
    {L : List (V × I)} (cover : ∀ i, i ∈ L)
    (p : V → V → Prop) (F : Family I) :
    (∃ W S, Fit p F W S) ↔ Embed p F (fun a b : Fin L.length => a < b) := by
  constructor
  · rintro ⟨W,S,h⟩
    exact embed_chain_of_fit cover h
  · intro h
    apply fit_of_embed_chain _ _ h
    · exact ⟨(by intro x; exact Nat.lt_irrefl _), (by intro x y z; exact Nat.lt_trans)⟩
    · intro a b
      rcases Nat.lt_trichotomy a.val b.val with ht | he | ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Or.inr ht)

end Constraints

namespace Arbitrary
def Eval {I : Type u} {T : Type v} (G : Template I → Prop) (r : T → T → Prop)
    (x y : I → T) := G (fun i j => r (x i) (y j))

theorem all_formulas {I : Type u} {T : Type v} {G : Template I → Prop}
    {L : List I} (cover : ∀ i, i ∈ L)
    (htest : Strict (Eval G (fun a b : Fin (2*L.length+1) => a < b)))
    {r : T → T → Prop} (hr : Strict r) (hT : Total r) :
    Strict (Eval G r) := by
  have collapse (x y : I → T) :
      ∃ rank : T → Fin (2*L.length+1),
        ∀ i a, ((rank (x i) < rank a) ↔ r (x i) a) ∧
               ((rank (y i) < rank a) ↔ r (y i) a) := by
    classical
    let D := L.map x ++ L.map y
    let w (b : T) := countPred (fun a => r a b) D
    have bound (b : T) : w b < 2*L.length+1 := by
      have h := count_mono (fun a => r a b) (fun _ : T => True) (fun _ _ => trivial) D
      rw [count_true] at h
      change w b ≤ D.length at h
      have hl : D.length = 2*L.length := by simp [D]; omega
      omega
    let rank (b : T) : Fin (2*L.length+1) := ⟨w b,bound b⟩
    have refl (a b : T) (hab : rank a < rank b) : r a b := by
      rcases hT a b with he | hf | hg
      · subst b
        exact False.elim (Nat.lt_irrefl _ hab)
      · exact hf
      · have hm := count_mono (fun k => r k b) (fun k => r k a)
          (fun _ e => hr.2 e hg) D
        exact False.elim (Nat.not_lt_of_ge hm hab)
    have fwd {a b : T} (ha : a ∈ D) (hab : r a b) : rank a < rank b :=
      count_strict (fun k => r k a) (fun k => r k b)
        (fun _ e => hr.2 e hab) (hr.1 a) hab ha
    refine ⟨rank,fun i a => ⟨⟨refl _ _, fwd ?_⟩,⟨refl _ _, fwd ?_⟩⟩⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (cover i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (cover i))
  constructor
  · intro x h
    rcases collapse x x with ⟨w,hw⟩
    apply htest.1 (fun i => w (x i))
    have he : (fun i j => w (x i) < w (x j)) = (fun i j => r (x i) (x j)) :=
      funext (fun i => funext (fun j => propext (hw i (x j)).1))
    unfold Eval at *
    simpa only [he] using h
  · intro x y z hx hy
    rcases collapse x y with ⟨w,hw⟩
    have ex (u : I → T) :
        (fun i j => w (x i) < w (u j)) = (fun i j => r (x i) (u j)) :=
      funext (fun i => funext (fun j => propext (hw i (u j)).1))
    have ey (u : I → T) :
        (fun i j => w (y i) < w (u j)) = (fun i j => r (y i) (u j)) :=
      funext (fun i => funext (fun j => propext (hw i (u j)).2))
    have hx' : Eval G (fun a b : Fin (2*L.length+1) => a < b)
        (fun i => w (x i)) (fun i => w (y i)) := by
      unfold Eval at *
      simpa only [ex y] using hx
    have hy' : Eval G (fun a b : Fin (2*L.length+1) => a < b)
        (fun i => w (y i)) (fun i => w (z i)) := by
      unfold Eval at *
      simpa only [ey z] using hy
    have hz := htest.2 hx' hy'
    unfold Eval at *
    simpa only [ex z] using hz

theorem chain_threshold_exact {I : Type u} {G : Template I → Prop}
    {L : List I} (cover : ∀ i, i ∈ L) :
    Strict (Eval G (fun a b : Fin (2*L.length+1) => a < b)) ↔
    ∀ (T : Type) (r : T → T → Prop), Strict r → Total r → Strict (Eval G r) := by
  constructor
  · intro h T r hr hT
    exact all_formulas cover h hr hT
  · intro h
    apply h
    · exact ⟨(by intro x; exact Nat.lt_irrefl _), (by intro a b c; exact Nat.lt_trans)⟩
    · intro a b
      rcases Nat.lt_trichotomy a.val b.val with ht | he | ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Or.inr ht)

theorem rel_is_formula {I : Type u} {T : Type v} (F : Family I) (r : T → T → Prop)
    (x y : I → T) :
    Rel F r x y ↔ Eval (fun B => ∃ A, F A ∧ ∀ i j, A i j → B i j) r x y :=
  Iff.rfl
def Free3 {I : Type u} (A B C : Template I) : Layer I → Layer I → Prop
  | .left i, .middle j => A i j
  | .middle i, .right j => B i j
  | .left i, .right j => C i j
  | _,_ => False

theorem free3_strict {I : Type u} {A B C : Template I}
    (h : ∀ i j, Comp A B i j → C i j) : Strict (Free3 A B C) := by
  constructor
  · intro i
    cases i <;> exact id
  · intro a b c e f
    cases a <;> cases b <;> cases c <;> simp only [Free3] at * <;> try contradiction
    exact h _ _ ⟨_,e,f⟩

def Admissible {I : Type u} (G : Template I → Prop) :=
  (∀ A, Strict A → ¬G A) ∧ ∀ A B C, G A → G B → (∀ i j, Comp A B i j → C i j) → G C

theorem all_posets {I : Type u} {T : Type v} {G : Template I → Prop}
    (h : Admissible G) {r : T → T → Prop} (hr : Strict r) : Strict (Eval G r) := by
  constructor
  · intro x hx
    apply h.1 (fun i j => r (x i) (x j)) _ hx
    exact ⟨(fun _ => hr.1 _), (by intro i j k a b; exact hr.2 a b)⟩
  · intro x y z hx hy
    apply h.2 (fun i j => r (x i) (y j)) (fun i j => r (y i) (z j)) _ hx hy
    rintro i j ⟨k,a,b⟩
    exact hr.2 a b

theorem poset_threshold_exact {I : Type u} {G : Template I → Prop} :
    Admissible G ↔ ∀ (T : Type u) (r : T → T → Prop), Strict r → Strict (Eval G r) := by
  constructor
  · intro h T r hr
    exact all_posets h hr
  · intro h
    constructor
    · intro A hA hh
      exact (h I A hA).1 id hh
    · intro A B C ha hb hc
      have strictLift := h _ _ (free3_strict hc)
      have xy : Eval G (Free3 A B C) Layer.left Layer.middle := ha
      have yz : Eval G (Free3 A B C) Layer.middle Layer.right := hb
      exact strictLift.2 xy yz

def ProfileFit {V : Type u} {I : Type v} (p : V → V → Prop) (G : Template I → Prop)
    (M : V → V → Template I) (E : (V × I) → (V × I) → Prop) :=
  (∀ a b, p a b ↔ G (M a b)) ∧
  (∀ a b, a ≠ b → ∃ i, E (a,i) (b,i) ∨ E (b,i) (a,i)) ∧
  Irrefl (Constraints.Positive
    (fun a b => ¬M b.1 a.1 b.2 a.2)
    (fun a b => M a.1 b.1 a.2 b.2 ∨ E a b))

theorem embed_any_of_fit {V : Type u} {I : Type v} {L : List (V×I)}
    (cover : ∀ i, i ∈ L)
    {p : V → V → Prop} {G : Template I → Prop}
    {M : V → V → Template I} {E : (V × I) → (V × I) → Prop}
    (h : ProfileFit p G M E) :
    ∃ u : V → I → Fin L.length, Function.Injective u ∧
      ∀ a b, p a b ↔ Eval G (·<·) (u a) (u b) := by
  rcases h with ⟨hG,hE,hC⟩
  rcases (Constraints.inequalities_iff L cover _ _).2 hC with ⟨r,bound,hW,hS⟩
  let u (a : V) (i : I) : Fin L.length := ⟨r (a,i),bound _⟩
  refine ⟨u,?_,?_⟩
  · intro a b eq
    apply Classical.byContradiction
    intro ne
    rcases hE a b ne with ⟨i,hi | hi⟩
    · have ht : (u a i).val < (u b i).val := hS _ _ (Or.inr hi)
      rw [eq] at ht
      exact Nat.lt_irrefl _ ht
    · have ht : (u b i).val < (u a i).val := hS _ _ (Or.inr hi)
      rw [eq] at ht
      exact Nat.lt_irrefl _ ht
  · intro a b
    have he : M a b = (fun i j => u a i < u b j) := by
      funext i j
      apply propext
      constructor
      · intro hm
        exact hS (a,i) (b,j) (Or.inl hm)
      · intro lt
        apply Classical.byContradiction
        intro hm
        exact Nat.not_lt_of_ge (hW (b,j) (a,i) hm) lt
    have hf := hG a b
    rw [he] at hf
    exact hf

theorem fit_any_of_embed {V : Type u} {I : Type v} {T : Type w} {L : List (V×I)}
    (cover : ∀ i, i ∈ L)
    {p : V → V → Prop} {G : Template I → Prop} {r : T → T → Prop}
    (hr : Strict r) (hT : Total r)
    (h : ∃ u : V → I → T, Function.Injective u ∧ ∀ a b, p a b ↔ Eval G r (u a) (u b)) :
    ∃ M E, ProfileFit p G M E := by
  classical
  rcases h with ⟨u,uinj,he⟩
  let M (a b : V) (i j : I) := r (u a i) (u b j)
  let E (a b : V×I) := M a.1 b.1 a.2 b.2
  let W (a b : V×I) := ¬E b a
  let S (a b : V×I) := E a b ∨ E a b
  refine ⟨M,E,he,?_,?_⟩
  · intro a b hne
    apply Classical.byContradiction
    intro bad
    apply hne
    apply uinj
    funext i
    rcases hT (u a i) (u b i) with heq | hp | hq
    · exact heq
    · exact False.elim (bad ⟨i,Or.inl hp⟩)
    · exact False.elim (bad ⟨i,Or.inr hq⟩)
  · change Irrefl (Constraints.Positive W S)
    let w (a : V×I) := countPred (fun b => E b a) L
    have hW (a b : V×I) (hw : W a b) : w a ≤ w b := by
      rcases hT (u a.1 a.2) (u b.1 b.2) with h0 | h1 | h2
      · apply count_mono _ _ _
        intro c hc
        change r (u c.1 c.2) (u a.1 a.2) at hc
        change r (u c.1 c.2) (u b.1 b.2)
        rwa [h0] at hc
      · exact count_mono _ _ (fun _ e => hr.2 e h1) L
      · exact False.elim (hw h2)
    have hS (a b : V×I) (hs : S a b) : w a < w b := by
      have h' : E a b := hs.elim id id
      exact count_strict (fun c => E c a) (fun c => E c b)
        (fun _ e => hr.2 e h') (hr.1 _) h' (cover a)
    intro a cyc
    exact Nat.lt_irrefl _ (Constraints.positive_bound hW hS cyc)

theorem embed_any_iff {V : Type u} {I : Type v} {L : List (V×I)}
    (cover : ∀ i, i ∈ L) (p : V → V → Prop) (G : Template I → Prop) :
    (∃ M E, ProfileFit p G M E) ↔
    ∃ u : V → I → Fin L.length, Function.Injective u ∧
      ∀ a b, p a b ↔ Eval G (·<·) (u a) (u b) := by
  constructor
  · rintro ⟨M,E,h⟩
    exact embed_any_of_fit cover h
  · intro h
    apply fit_any_of_embed cover _ _ h
    · exact ⟨(by intro x; exact Nat.lt_irrefl _), (by intro x y z; exact Nat.lt_trans)⟩
    · intro a b
      rcases Nat.lt_trichotomy a.val b.val with ht | he | ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Or.inr ht)


end Arbitrary

namespace NeedsNegation

def A (i j : Fin 3) : Prop := i.val ≠ 0 ∨ j.val = 2
def B (i j : Fin 3) : Prop := i.val ≠ 0 ∨ j.val ≠ 0
def Full : Template (Fin 3) := fun _ _ => True
def G (P : Template (Fin 3)) : Prop := P=A ∨ P=Full

theorem admissible : Arbitrary.Admissible G := by
  have hp : ∀ P, G P → ∀ i, P i 2 ∧ P 2 i := by
    intro P h i
    rcases h with h | h <;> subst P <;> simp [A,Full]
  constructor
  · intro P ir h
    exact ir.1 2 ((hp P h 2).1)
  · intro P Q C hP hQ hC
    right
    funext i j
    exact propext ⟨fun _ => trivial, fun _ => hC i j ⟨2,(hp P hP i).1,(hp Q hQ j).2⟩⟩

theorem not_monotone : ¬ (∀ P Q, (∀ i j, P i j → Q i j) → G P → G Q) := by
  intro h
  have hAB : ∀ i j, A i j → B i j := by
    intro i j he
    rcases he with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have g := h A B hAB (Or.inl rfl)
  rcases g with he | he
  · have hg := congrFun (congrFun he (0 : Fin 3)) (1 : Fin 3)
    simp [A,B] at hg
  · have hg := congrFun (congrFun he (0 : Fin 3)) (0 : Fin 3)
    simp [Full,B] at hg

def x (i : Fin 3) : Fin 4 := if i.val=0 then 2 else 0
def ya (j : Fin 3) : Fin 4 := if j.val=2 then 3 else 1
def yb (j : Fin 3) : Fin 4 := if j.val=0 then 1 else 3

theorem actual_A : (fun i j => x i < ya j) = A := by
  funext i j
  apply propext
  simp only [A, x, ya]
  split <;> split <;> simp_all

theorem actual_B : (fun i j => x i < yb j) = B := by
  funext i j
  apply propext
  simp only [B,x,yb]
  split <;> split <;> simp_all

theorem no_positive_on_chain : ¬ (∃ F : Family (Fin 3),
    ∀ x y : Fin 3 → Fin 4, Rel F (·<·) x y ↔ Arbitrary.Eval G (·<·) x y) := by
  rintro ⟨F,h⟩
  have ga : Arbitrary.Eval G (·<·) x ya := by
    unfold Arbitrary.Eval
    rw [actual_A]
    exact Or.inl rfl
  rcases (h x ya).2 ga with ⟨C,hC,ha⟩
  have hb : Rel F (·<·) x yb := by
    refine ⟨C,hC,fun i j e => ?_⟩
    have eq : ∀ j, (ya j).val ≤ (yb j).val := by
      intro k
      simp only [ya,yb]
      split <;> split <;> simp_all <;> omega
    exact Nat.lt_of_lt_of_le (ha i j e) (eq j)
  have gb := (h x yb).1 hb
  unfold Arbitrary.Eval at gb
  rw [actual_B] at gb
  -- Prove B is disallowed directly; its two possible equalities distinguish at (0,1) and (0,0).
  rcases gb with he | he
  · have hg := congrFun (congrFun he (0 : Fin 3)) (1 : Fin 3)
    simp [A,B] at hg
  · have hg := congrFun (congrFun he (0 : Fin 3)) (0 : Fin 3)
    simp [Full,B] at hg

end NeedsNegation


end TupleOrders

#print axioms TupleOrders.free_trans
#print axioms TupleOrders.all_posets_iff
#print axioms TupleOrders.count_strict
#print axioms TupleOrders.ranked_trans
#print axioms TupleOrders.exact_gap
#print axioms TupleOrders.rank_closed_of_test
#print axioms TupleOrders.chain_test_iff

#print axioms TupleOrders.stack_step
#print axioms TupleOrders.test_forces_irrefl
#print axioms TupleOrders.strict_chain_iff
#print axioms TupleOrders.strict_all_posets_iff

#print axioms TupleOrders.Sharp.swap_swap
#print axioms TupleOrders.Sharp.match_lift
#print axioms TupleOrders.Sharp.fin_inj_bound
#print axioms TupleOrders.Sharp.packed_intervals
#print axioms TupleOrders.Sharp.match_trans_small
#print axioms TupleOrders.Sharp.perm_increasing_id
#print axioms TupleOrders.Sharp.match_sharp

#print axioms TupleOrders.Separation.lift
#print axioms TupleOrders.Separation.strict_total
#print axioms TupleOrders.Separation.fail_poset

#print axioms TupleOrders.Constraints.path_append
#print axioms TupleOrders.Constraints.positive_bound
#print axioms TupleOrders.Constraints.inequalities_iff
#print axioms TupleOrders.Constraints.fit_of_embed_chain
#print axioms TupleOrders.Constraints.embed_chain_of_fit
#print axioms TupleOrders.Constraints.embedding_test_iff

#print axioms TupleOrders.Arbitrary.all_formulas

#print axioms TupleOrders.Sharp.match_irrefl
#print axioms TupleOrders.Sharp.match_formula_sharp
#print axioms TupleOrders.Arbitrary.chain_threshold_exact
#print axioms TupleOrders.Arbitrary.rel_is_formula

#print axioms TupleOrders.Arbitrary.free3_strict
#print axioms TupleOrders.Arbitrary.all_posets
#print axioms TupleOrders.Arbitrary.poset_threshold_exact
#print axioms TupleOrders.Arbitrary.embed_any_of_fit

#print axioms TupleOrders.Arbitrary.fit_any_of_embed
#print axioms TupleOrders.Arbitrary.embed_any_iff

#print axioms TupleOrders.NeedsNegation.admissible
#print axioms TupleOrders.NeedsNegation.not_monotone
#print axioms TupleOrders.NeedsNegation.actual_A
#print axioms TupleOrders.NeedsNegation.actual_B
#print axioms TupleOrders.NeedsNegation.no_positive_on_chain
