
namespace Wider70MovingLine
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom Wider70FoldedExact

def depth (h : Nat) (p : P) : Int := h+p.1-p.2

theorem raw_source_has_old {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p q : P} (R : raw everywhere C (jets h) n p q) : meets C n p := by
  rcases R with ⟨u,f,_⟩|J
  · exact source_old f
  · exact jet_source_old W N J

theorem head_birth_from_reverse {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p u : P} (F : freshHead everywhere C (n+1) p u) :
    modelAdded everywhere C (jets h) n u p := by
  have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using F.2.2.1
  have edge := (F.2.2.2 u).mpr rfl
  rcases (W.step n N p u).mp edge with old|(direct|reverse)
  · exact (notOld ⟨u,old⟩).elim
  · exact (notOld (raw_source_has_old W N direct.1.1)).elim
  · exact reverse

theorem turn_switches_direction {u p q : P} (ne : u≠p) (move : turn u p q) :
    diag p q ↔ ¬diag u p := by
  rcases u with ⟨a,b⟩
  rcases p with ⟨x,y⟩
  rcases q with ⟨j,k⟩
  have E : ¬(x-a=0 ∧ y-b=0) := by
    rintro ⟨A,B⟩
    exact ne (Prod.ext (by omega) (by omega))
  simp only [turn,dxdy] at move
  unfold diag
  by_cases A : x-a=0 <;> by_cases B : y-b=0 <;> simp [A,B] at move <;> omega

theorem unit_diag_parity (h : Nat) {p q : P} (M : UnitMove p q) (N : p≠q) :
    (diag p q → (depth h q-depth h p)%2=0) ∧
      (¬diag p q → (depth h q-depth h p)%2=1) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  have NE : ¬(x=a ∧ y=b) := by rintro ⟨rfl,rfl⟩; exact N rfl
  unfold UnitMove at M
  unfold depth diag
  constructor <;> intro h <;> omega

theorem jet_moving_line_phase {h n : Nat} {p q : P} (E : jets h n p q) :
    n%2=0 ∧ diag p q ∧ depth h q % 2 = ((n/2:Nat):Int)%2 := by
  rcases E with ⟨m,_,_,rfl,rfl,rfl⟩|⟨m,_,_,rfl,a,b⟩
  · simp only [diag,depth] 
    omega
  · rcases p with ⟨a1,a2⟩
    rcases q with ⟨b1,b2⟩
    simp only [NarrowRoomWall.swap,Prod.mk.injEq] at a b
    simp only [diag,depth]
    omega

theorem live_clock_phase {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    (p u : P) (F : freshHead everywhere C n p u) :
    (diag u p ↔ n%2=1) ∧ depth h p % 2 = ((n/2:Nat):Int)%2 := by
  induction n generalizing p u with
  | zero => exact (Nat.lt_irrefl _ F.2.1).elim
  | succ n ih =>
    have lim : n<2*h := by omega
    have birth := head_birth_from_reverse W lim F
    rcases birth.1.1 with ⟨v,old,turn⟩|J
    · obtain ⟨kind,P⟩ := ih (Nat.le_of_lt lim) u v old
      have vu : v≠u := by
        intro eq
        subst v
        exact shape_no_loop W n (Nat.le_of_lt lim) _ ((old.2.2.2 _).mpr rfl)
      have up : u≠p := by
        intro eq
        subst u
        exact shape_no_loop W (n+1) N _ ((F.2.2.2 _).mpr rfl)
      have next := turn_switches_direction vu turn
      have unit := unit_flip (shape_unit W N p u ((F.2.2.2 _).mpr rfl))
      have parity := unit_diag_parity h unit up
      constructor
      · rw [next,kind]
        omega
      · by_cases D : diag u p
        · have K : ¬diag v u := next.mp D
          have z : n%2≠1 := fun d=>K (kind.mpr d)
          have now : n%2=0 := by omega
          have eq := parity.1 D
          omega
        · have K : diag v u := Classical.byContradiction (fun x=>D (next.mpr x))
          have now := kind.mp K
          have eq := parity.2 D
          omega
    · obtain ⟨even,geom,par⟩ := jet_moving_line_phase J
      exact ⟨⟨fun _=>by omega,fun _=>geom⟩,by omega⟩

#print axioms Wider70MovingLine.head_birth_from_reverse
#print axioms Wider70MovingLine.live_clock_phase
end Wider70MovingLine

namespace Wider70MovingLine
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom Wider70FoldedExact

def BorderGuards (h : Nat) (C : History) : Prop :=
  ∀ n, n<2*h → n%2=0 → ∀ u v p : P,
    lower u → lower p → freshHead everywhere C n u v →
    (depth h u=((n/2:Nat):Int) ∨ depth h u=((n/2:Nat):Int)+2) →
    2*depth h p<(n+1:Nat) → turn v u p →
    meets C n p ∨ (diag u p ∧ C n (crossA u p) (crossB u p))

theorem velocity_from_two_border_bands {h n : Nat} {C : History}
    (W : Shape h C) (guards : BorderGuards h C) (N : n≤2*h)
    (p u : P) (Lp : lower p) (head : freshHead everywhere C n p u) :
    (n:Int)≤2*depth h p := by
  induction n generalizing p u with
  | zero => exact (Nat.lt_irrefl _ head.2.1).elim
  | succ n ih =>
    have lim : n<2*h := by omega
    have birth := head_birth_from_reverse W lim head
    have pr := (exact_fresh_projected W N p u Lp).mp head
    have Lu0 := ((pr.2.2.2 u).mpr rfl).2.2
    rcases birth.1.1 with ⟨v,old,turn⟩|J
    · have Lu : lower u := by
        have diff := no_diagonal_fresh_head W (Nat.le_of_lt lim) old
        unfold closedHalf at Lu0
        unfold lower
        omega
      have speed := ih (Nat.le_of_lt lim) u v Lu old
      obtain ⟨phase,par⟩ := live_clock_phase W (Nat.le_of_lt lim) u v old
      have U := unit_flip (shape_unit W N p u ((head.2.2.2 _).mpr rfl))
      by_cases ev : n%2=0
      · by_cases G : ((n+1:Nat):Int)≤2*depth h p
        · exact G
        · have bad : 2*depth h p<((n+1:Nat):Int) := by omega
          have small : depth h u ≤ ((n/2:Nat):Int)+2 := by
            unfold UnitMove at U
            unfold depth at *
            omega
          have lowerBound : ((n/2:Nat):Int)≤depth h u := by omega
          have layers : depth h u=((n/2:Nat):Int) ∨ depth h u=((n/2:Nat):Int)+2 := by omega
          rcases guards n lim ev u v p Lu Lp old layers (by simpa only [Nat.succ_eq_add_one] using bad)
            turn with occupied|cross
          · have absent : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using head.2.2.1
            exact (absent occupied).elim
          · exact (birth.1.2.2 cross).elim
      · have odd : n%2=1 := by omega
        have newAxis : ¬diag u p := by
          intro d
          have M : v≠u := by
            intro e
            subst v
            exact shape_no_loop W n (Nat.le_of_lt lim) u ((old.2.2.2 _).mpr rfl)
          exact (turn_switches_direction M turn).mp d (phase.mpr odd)
        have gain : depth h u-1 ≤ depth h p := by
          unfold UnitMove at U
          unfold diag at newAxis
          unfold depth
          omega
        omega
    · rcases J with ⟨m,lo,hi,time,e,f⟩|⟨m,lo,hi,time,e,f⟩
      · rw [f]
        unfold depth
        omega
      · have A := congrArg Prod.fst e
        have B := congrArg Prod.snd e
        simp only [NarrowRoomWall.swap] at A B
        unfold closedHalf at Lu0
        omega

theorem exact_room_quiet_of_two_border_bands {h : Nat} {C : History}
    (W : Shape h C) (guards : BorderGuards h C) : empty C (2*h) := by
  apply (exact_half_exhaustion_iff W (by omega)).mp
  intro p u f
  have speed := velocity_from_two_border_bands W guards (by omega) p u f.1
    ((exact_fresh_projected W (by omega) p u f.1).mpr f)
  have P := f.1
  unfold lower at P
  unfold depth at speed
  omega

#print axioms Wider70MovingLine.velocity_from_two_border_bands
#print axioms Wider70MovingLine.exact_room_quiet_of_two_border_bands
end Wider70MovingLine
