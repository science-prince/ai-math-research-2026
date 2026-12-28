import Lean
/- Native semantic mirror only: Lean core arithmetic and concrete unordered pairs. -/
namespace Sym2
inductive Rel (α : Type) : α × α → α × α → Prop
  | refl (x y : α) : Rel α (x, y) (x, y)
  | swap (x y : α) : Rel α (x, y) (y, x)

def Rel.setoid (α : Type) : Setoid (α × α) where
  r := Rel α
  iseqv := ⟨fun ⟨x,y⟩ => .refl x y,
    fun h => by cases h <;> constructor,
    fun h k => by cases h <;> cases k <;> constructor⟩

@[simp] theorem rel_iff' {α : Type} {p q : α × α} :
    Rel α p q ↔ p = q ∨ p = q.swap := by
  constructor
  · intro h; cases h <;> simp
  · rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    rintro (h | h) <;> cases h <;> constructor
end Sym2

abbrev Sym2 (α : Type) := Quot (Sym2.Rel α)
protected abbrev Sym2.mk {α : Type} (a b : α) : Sym2 α := Quot.mk (Sym2.Rel α) (a,b)
notation "s(" a ", " b ")" => Sym2.mk a b

@[simp] protected theorem Sym2.eq {α : Type} {a b c d : α} :
    s(a,b) = s(c,d) ↔ Sym2.Rel α (a,b) (c,d) := by
  constructor
  · exact Quotient.exact (s := Sym2.Rel.setoid α)
  · exact Quot.sound

private theorem finAddVal {n} (a b : Fin n) :
    (a+b).val = if a.val+b.val<n then a.val+b.val else a.val+b.val-n := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have ha:=a.isLt
    have hb:=b.isLt
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

@[simp] private theorem finAddLeft {n} (a b c : Fin n) :
    a+b=a+c ↔ b=c := by
  constructor
  · intro h
    have hb:=b.isLt
    have hc:=c.isLt
    have hv := congrArg Fin.val h
    rw [finAddVal a b,finAddVal a c] at hv
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  · rintro rfl
    rfl

@[simp] private theorem finAddRight {n} (a b c : Fin n) :
    a+c=b+c ↔ a=b := by
  have comm (x y : Fin n) : x+y=y+x := by
    apply Fin.ext
    simp [Fin.val_add, Nat.add_comm]
  rw [comm a c, comm b c, finAddLeft]

namespace Matrix
def vecEmpty {α : Type} : Fin 0 → α := Fin.elim0
def vecCons {α : Type} {n : Nat} (x : α) (u : Fin n → α) :
    Fin (n+1) → α := Fin.cases x u
syntax "![" term,* "]" : term
macro_rules
  | `(![$term:term, $terms:term,*]) => `(vecCons $term ![$terms,*])
  | `(![$term:term]) => `(vecCons $term ![])
  | `(![]) => `(vecEmpty)
@[simp] theorem vals {α : Type} (a b c d e : α) :
    ![a,b,c,d,e] 0 = a ∧ ![a,b,c,d,e] 1 = b ∧ ![a,b,c,d,e] 2 = c ∧
      ![a,b,c,d,e] 3 = d ∧ ![a,b,c,d,e] 4 = e :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end Matrix

private theorem layerCases (i : Fin 5) : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
macro "fin_cases " a:ident "," b:ident : tactic =>
  `(tactic| (rcases layerCases $a with h|h|h|h|h <;> subst $a) <;>
    (rcases layerCases $b with h|h|h|h|h <;> subst $b))


namespace Mirror
private theorem listCount {α β : Type} [DecidableEq β] (A : List α) (B : List β)
    (r : α → β → Prop) (nd : A.Nodup)
    (hit : ∀ a ∈ A, ∃ b ∈ B, r a b)
    (one : ∀ b ∈ B, ∀ a ∈ A, ∀ a' ∈ A, r a b → r a' b → a = a') :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.1 nd
    obtain ⟨b,hb,hr⟩ := hit a List.mem_cons_self
    have h := ih (B.erase b) hnd (by
      intro x hx
      obtain ⟨y, hy, hry⟩ := hit x (List.mem_cons_of_mem a hx)
      have hne : y ≠ b := by
        rintro rfl
        have hEq := one y hy a List.mem_cons_self x (List.mem_cons_of_mem a hx) hr hry
        exact hna (hEq.symm ▸ hx)
      exact ⟨y, (List.mem_erase_of_ne hne).2 hy, hry⟩) (by
      intro y hy x hx x' hx'
      exact one y (List.mem_of_mem_erase hy) x (List.mem_cons_of_mem a hx)
        x' (List.mem_cons_of_mem a hx'))
    have len := List.length_erase_of_mem hb
    have pos := List.length_pos_of_mem hb
    simp only [List.length_cons]
    omega

private def pairList {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a,b)

@[simp] private theorem pairList_mem {α β : Type} {A : List α} {B : List β} {p : α × β} :
    p ∈ pairList A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  rcases p with ⟨x,y⟩
  simp [pairList, and_left_comm, eq_comm]

@[simp] private theorem pairList_length {α β : Type} (A : List α) (B : List β) :
    (pairList A B).length = A.length * B.length := by
  induction A with
  | nil => simp [pairList]
  | cons a A ih =>
    change ((B.map fun b => (a,b)) ++ pairList A B).length = (a::A).length * B.length
    rw [List.length_append, List.length_map, ih]
    simp [Nat.add_mul, Nat.add_comm]

private theorem pairList_nodup {α β : Type} {A : List α} {B : List β}
    (ha : A.Nodup) (hb : B.Nodup) : (pairList A B).Nodup := by
  rw [pairList, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact hb.imp fun h e => h (congrArg Prod.snd e)
  · apply ha.imp
    intro a b hab p hp q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hq
    intro heq
    exact hab (congrArg Prod.fst heq)

private noncomputable def uniq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::A => if a ∈ uniq A then uniq A else a :: uniq A

@[simp] private theorem uniq_mem {α : Type} [DecidableEq α] (A : List α) (a : α) :
    a ∈ uniq A ↔ a ∈ A := by
  induction A with
  | nil => simp [uniq]
  | cons x A ih =>
    by_cases h : x ∈ uniq A
    · simp only [uniq, h, if_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | ha)
        · exact (ih).1 h
        · exact ha
    · simp [uniq, h, ih]

private theorem uniq_nodup {α : Type} [DecidableEq α] (A : List α) :
    (uniq A).Nodup := by
  induction A with
  | nil => simp [uniq]
  | cons a A ih =>
    by_cases h : a ∈ uniq A <;> simp only [uniq, h, if_true, if_false, List.nodup_cons, ih,
      and_true, not_false_eq_true]

abbrev V n := Fin 5 × Fin n

def Adj {n} (x y : V n) : Prop :=
  x ≠ y ∧ ((x.1+1=y.1 ∨ y.1+1=x.1) ∨ (y.1+1=x.1 ∨ x.1+1=y.1))

private theorem adjSymm {n} (x y : V n) : Adj x y ↔ Adj y x := by
  simp only [Adj]
  constructor <;> intro h <;> exact ⟨h.1.symm, h.2.symm⟩

def Edge {n} : Sym2 (V n) → Prop :=
  Quot.lift (fun p => Adj p.1 p.2) fun _ _ r => by
    cases r
    · rfl
    · exact propext (adjSymm _ _)

private def vertices (n : Nat) : List (V n) := pairList (List.finRange 5) (List.finRange n)

private def edgeUniverse (n : Nat) : List (Sym2 (V n)) :=
  (pairList (vertices n) (vertices n)).map fun p => s(p.1,p.2)

private theorem universe_complete {n} (e : Sym2 (V n)) : e ∈ edgeUniverse n := by
  induction e using Quot.ind with
  | mk p =>
    rcases p with ⟨x,y⟩
    apply List.mem_map.2
    exact ⟨(x,y),by simp [vertices],rfl⟩

noncomputable def missing {n} (H : List (Sym2 (V n))) : List (Sym2 (V n)) := by
  classical
  exact (uniq (edgeUniverse n)).filter fun e => decide (Edge e ∧ e ∉ H)

@[simp] theorem missing_iff {n} (H : List (Sym2 (V n))) (e : Sym2 (V n)) :
    e ∈ missing H ↔ Edge e ∧ e ∉ H := by
  classical
  simp [missing, universe_complete]

private theorem oddCycle (f : Fin 5 → Fin 2) : ∃ i, f i = f (i+1) := by
  apply Classical.byContradiction
  intro h
  have ne (i : Fin 5) : f i ≠ f (i+1) := fun hi => h ⟨i,hi⟩
  have h0 := ne 0
  have h1 := ne 1
  have h2 := ne 2
  have h3 := ne 3
  have h4 := ne 4
  simp only [Fin.reduceAdd, Fin.isValue] at h0 h1 h2 h3 h4
  omega

private theorem next_ne (i : Fin 5) : i ≠ i+1 := by
  rcases layerCases i with rfl|rfl|rfl|rfl|rfl <;> decide

def IsBipartite {n} (H : List (Sym2 (V n))) :=
  ∃ c : V n → Fin 2, ∀ {x y : V n}, s(x,y) ∈ H → c x ≠ c y

theorem blowupC5_tight_native (n : Nat) (_hn : 0<n) (H : List (Sym2 (V n)))
    (_hH : ∀ e ∈ H, Edge e) (hBip : IsBipartite H) :
    n^2 ≤ (missing H).length := by
  obtain ⟨c,hc⟩ := hBip
  let v (p : Fin n × Fin n) (i : Fin 5) :=
    (i, ![p.1,p.2,p.1,p.2,p.1+p.2] i)
  classical
  let U := pairList (List.finRange n) (List.finRange n)
  rw [show n^2=U.length by simp [U,Nat.pow_succ]]
  apply listCount U (missing H) (fun p e => ∃ i, e=s(v p i,v p (i+1)))
  · exact pairList_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  · intro p _
    obtain ⟨i,h⟩ := oddCycle (c ∘ v p)
    have ha : Adj (v p i) (v p (i+1)) :=
      ⟨fun ht => next_ne i (congrArg Prod.fst ht), .inl (.inl rfl)⟩
    exact ⟨s(v p i,v p (i+1)), (missing_iff _ _).2 ⟨ha, fun t => hc t h⟩, i, rfl⟩
  · rintro e _ p _ q _ ⟨i,rfl⟩ ⟨j,h⟩
    fin_cases i,j <;> ext <;> simp_all [v, Fin.isValue] <;> cases h <;> simp_all

theorem blowupC5_tight_native_robust (n : Nat) (_hn : 0<n) (H : List (Sym2 (V n)))
    (_hH : ∀ e ∈ H, Edge e) (hBip : IsBipartite H) :
    n^2 ≤ (missing H).length := by
  obtain ⟨c,hc⟩ := hBip
  let _ : NeZero n := ⟨Nat.ne_of_gt _hn⟩
  let v (p : Fin n × Fin n) (i : Fin 5) :=
    (i, ![p.1,p.2,p.1,p.2,p.1+p.2] i)
  classical
  let U := pairList (List.finRange n) (List.finRange n)
  rw [show n^2=U.length by simp [U,Nat.pow_succ]]
  apply listCount U (missing H) (fun p e => ∃ i, e=s(v p i,v p (i+1)))
  · exact pairList_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  · intro p _
    obtain ⟨i,h⟩ := oddCycle (c ∘ v p)
    have ha : Adj (v p i) (v p (i+1)) :=
      ⟨fun ht => next_ne i (congrArg Prod.fst ht), .inl (.inl rfl)⟩
    exact ⟨s(v p i,v p (i+1)), (missing_iff _ _).2 ⟨ha, fun t => hc t h⟩, i, rfl⟩
  · rintro e _ p _ q _ ⟨i,rfl⟩ ⟨j,h⟩
    fin_cases i,j <;> ext <;> simp_all [v] <;> cases h <;> simp_all

#print axioms uniq_nodup
#print axioms oddCycle
#print axioms blowupC5_tight_native
#print axioms blowupC5_tight_native_robust
end Mirror
