
namespace Wider70MirrorBarrier
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail

def onAxis (p : P) : Prop := p.1=p.2

theorem axis_iff_swap (p : P) : onAxis p ↔ swap p=p := by
  constructor
  · intro h
    exact Prod.ext h.symm h
  · intro h
    exact (congrArg Prod.fst h).symm

theorem seed_no_axis_pair {h : Nat} {p q : P}
    (f : fixed h p q) (a : onAxis p) (b : onAxis q) : False := by
  have D {p q : P} (f : fixedDirect h p q) (a : onAxis p) (b : onAxis q) : False := by
    rcases f with ⟨i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,hi,rfl,rfl|rfl⟩
    all_goals
      simp only [onAxis,NarrowRoomWall.swap,roof,rear,rearRight,rearUp,Int.natCast_add,
        Int.natCast_one] at a b
      omega
  exact f.elim (fun d=>D d a b) (fun d=>D d b a)

theorem jet_no_axis_pair {h n : Nat} {p q : P}
    (f : jets h n p q) (a : onAxis p) (b : onAxis q) : False := by
  have D {p q : P} (f : leftJet h n p q) (a : onAxis p) (b : onAxis q) : False := by
    rcases f with ⟨m,_,_,_,rfl,rfl⟩
    simp only [onAxis] at a b
    omega
  exact f.elim (fun d=>D d a b) (fun d=>D d a.symm b.symm)

def axisFree (C : History) (n : Nat) : Prop :=
  ∀ p q : P, onAxis p → onAxis q → ¬C n p q

theorem no_axis_fresh_of_axisFree {C : History} {n : Nat} (B : axisFree C n)
    (S : SymAt C n) {p u : P} (A : onAxis p) :
    ¬freshHead everywhere C n p u := by
  intro f
  have e := (f.2.2.2 u).mpr rfl
  have mirror := S p u e
  rw [(axis_iff_swap p).mp A] at mirror
  have axisU := (axis_iff_swap u).mpr ((f.2.2.2 (swap u)).mp mirror)
  exact B p u A axisU e

theorem no_diagonal_line_growth {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) : axisFree C n := by
  induction n with
  | zero =>
    intro p q a b e
    exact seed_no_axis_pair ((W.seed p q).mp e) a b
  | succ n ih =>
    have t : n<2*h := by omega
    have old := ih (Nat.le_of_lt t)
    have S := shape_mirror W n (Nat.le_of_lt t)
    have impossible {p q : P} (a : onAxis p) (b : onAxis q)
        (r : raw everywhere C (jets h) n p q) : False := by
      rcases r with ⟨u,head,_⟩|jet
      · exact no_axis_fresh_of_axisFree old S a head
      · exact jet_no_axis_pair jet a b
    intro p q a b e
    rcases (W.step n t p q).mp e with o|(pq|qp)
    · exact old p q a b o
    · exact impossible a b pq.1.1
    · exact impossible b a qp.1.1

theorem no_diagonal_fresh_head {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
    p.1≠p.2 :=
  fun a=> no_axis_fresh_of_axisFree (no_diagonal_line_growth W N) (shape_mirror W n N) a f

theorem fresh_has_distinct_mirror {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
    swap p≠p ∧ freshHead everywhere C n (swap p) (swap u) := by
  refine ⟨fun eq=>no_diagonal_fresh_head W N f ((axis_iff_swap p).mpr eq),?_⟩
  exact swap_fresh (shape_mirror W n N) (shape_mirror W (n-1) (by omega)) f

#print axioms Wider70MirrorBarrier.no_diagonal_line_growth
#print axioms Wider70MirrorBarrier.no_diagonal_fresh_head
#print axioms Wider70MirrorBarrier.fresh_has_distinct_mirror
end Wider70MirrorBarrier
