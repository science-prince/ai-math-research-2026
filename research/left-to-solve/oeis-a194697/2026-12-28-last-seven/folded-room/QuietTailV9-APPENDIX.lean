
namespace Wider70HalfRoom
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier

def UnitMove (p q : P) : Prop :=
  -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1

theorem unit_flip {p q : P} (u : UnitMove p q) : UnitMove q p := by
  unfold UnitMove at *
  omega

theorem fixed_unit {h : Nat} {p q : P} (f : fixed h p q) : UnitMove p q := by
  have D {p q : P} (e : fixedDirect h p q) : UnitMove p q := by
    rcases e with ⟨i,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,_,rfl,(rfl|rfl)⟩
    all_goals
      simp only [UnitMove,NarrowRoomWall.swap,roof,rear,rearRight,rearUp,Int.natCast_add,Int.natCast_one]
      omega
  exact f.elim (fun e=>D e) (fun e=>unit_flip (D e))

theorem jets_unit {h n : Nat} {p q : P} (f : jets h n p q) : UnitMove p q := by
  have D {p q : P} (e : leftJet h n p q) : UnitMove p q := by
    rcases e with ⟨m,_,_,_,rfl,rfl⟩
    unfold UnitMove
    omega
  rcases f with L|R
  · exact D L
  · have m := D R
    simp only [UnitMove,NarrowRoomWall.swap] at m ⊢
    omega

theorem turn_unit {u p q : P} (U : UnitMove u p) (e : turn u p q) : UnitMove p q := by
  simp only [turn,dxdy] at e
  unfold UnitMove at *
  by_cases A : p.1-u.1=0 <;> by_cases B : p.2-u.2=0 <;> simp [A,B] at e <;> omega

theorem shape_unit {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h) :
    ∀ p q, C n p q → UnitMove p q := by
  induction n with
  | zero => exact fun p q e => fixed_unit ((W.seed p q).mp e)
  | succ n ih =>
    have lim : n<2*h := by omega
    have old := ih (Nat.le_of_lt lim)
    have rawUnit {p q : P} (move : raw everywhere C (jets h) n p q) : UnitMove p q := by
      rcases move with ⟨u,head,turn⟩|jet
      · exact turn_unit (unit_flip (old _ _ ((head.2.2.2 _).mpr rfl))) turn
      · exact jets_unit jet
    intro p q e
    rcases (W.step n lim p q).mp e with a|(a|a)
    · exact old _ _ a
    · exact rawUnit a.1.1
    · exact unit_flip (rawUnit a.1.1)

theorem crossing_neighbor_is_mirror {p q : P} (U : UnitMove p q)
    (a : p.1<p.2) (b : q.2<q.1) : p.2=p.1+1 ∧ q=swap p := by
  unfold UnitMove at U
  refine ⟨by omega,Prod.ext ?_ ?_⟩
  · change q.1=p.2; omega
  · change q.2=p.1; omega

theorem lower_neighbors_exact_domain {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P} (E : C n p q) (a : p.1<p.2) :
    q.1≤q.2 ∨ (p.2=p.1+1 ∧ q=swap p) := by
  by_cases b : q.1≤q.2
  · exact .inl b
  · exact .inr (crossing_neighbor_is_mirror (shape_unit W N _ _ E) a (by omega))

theorem raw_no_axis_pair {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (E : raw everywhere C (jets h) n p q) (a : onAxis p) (b : onAxis q) : False := by
  rcases E with ⟨u,head,_⟩|jet
  · exact no_diagonal_fresh_head W N head a
  · exact jet_no_axis_pair jet a b

theorem raw_mirror {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (E : raw everywhere C (jets h) n p q) :
    raw everywhere C (jets h) n (swap p) (swap q) := by
  rcases E with ⟨u,head,turn⟩|jet
  · have D : u≠p := by
      rintro rfl
      exact shape_no_loop W n N _ ((head.2.2.2 _).mpr rfl)
    exact .inl ⟨swap u,swap_fresh (shape_mirror W n N)
      (shape_mirror W (n-1) (by omega)) head,turn_swap D turn⟩
  · exact .inr (jet_swap jet)

theorem mirrored_bridge_not_blocked {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p : P) :
    modelAdded everywhere C (jets h) n p (swap p) ↔
      raw everywhere C (jets h) n p (swap p) ∧ ¬C n p (swap p) := by
  have left : onAxis (crossA p (swap p)) := rfl
  have right : onAxis (crossB p (swap p)) := rfl
  refine ⟨fun o=>⟨o.1.1,o.1.2.1⟩,?_⟩
  rintro ⟨R,F⟩
  refine ⟨⟨R,F,fun e=>no_diagonal_line_growth W N _ _ left right e.2⟩,?_⟩
  rintro ⟨_,D|D⟩
  · exact raw_no_axis_pair W N D.1 left right
  · exact raw_no_axis_pair W N D.1 right left

theorem bridge_crossing_update {h n : Nat} {C : History}
    (W : Shape h C) (N : n<2*h) (p : P) :
    C (n+1) p (swap p) ↔ C n p (swap p) ∨ raw everywhere C (jets h) n p (swap p) := by
  have nvalid := Nat.le_of_lt N
  constructor
  · intro E
    rcases (W.step n N p (swap p)).mp E with old|(a|a)
    · exact .inl old
    · exact .inr ((mirrored_bridge_not_blocked W nvalid p).mp a).1
    · have A := raw_mirror W nvalid a.1.1
      exact .inr (by simpa only [swap_swap] using A)
  · rintro (old|R)
    · exact (W.step n N p (swap p)).mpr (.inl old)
    · by_cases old : C n p (swap p)
      · exact (W.step n N p (swap p)).mpr (.inl old)
      · exact (W.step n N p (swap p)).mpr
          (.inr (.inl ((mirrored_bridge_not_blocked W nvalid p).mpr ⟨R,old⟩)))

#print axioms Wider70HalfRoom.shape_unit
#print axioms Wider70HalfRoom.lower_neighbors_exact_domain
#print axioms Wider70HalfRoom.mirrored_bridge_not_blocked
#print axioms Wider70HalfRoom.bridge_crossing_update
end Wider70HalfRoom

namespace Wider70FoldedExact
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom

def lower (p : P) : Prop := p.1<p.2
def closedHalf (p : P) : Prop := p.1≤p.2

def projected (C : History) : History :=
  fun n p q=>C n p q ∧ closedHalf p ∧ closedHalf q

theorem lower_closed {p : P} (l : lower p) : closedHalf p :=
  Int.le_of_lt l

theorem old_projected_monotone {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (F : meets (projected C) n p) : meets (projected C) (n+1) p := by
  rcases F with ⟨q,e,l,r⟩
  exact ⟨q,(W.step n N p q).mpr (.inl e),l,r⟩

theorem lower_jet_source_touched {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p q : P} (P : lower p) (J : jets h n p q) : meets (projected C) n p := by
  rcases J with L|R
  · obtain ⟨m,_,mh,_,rfl,_⟩ := L
    have pEq : (2*(m:Int),(h:Int)+m) = roof h (2*m) := by
      simp only [roof,Int.natCast_mul,Prod.mk.injEq]
      omega
    refine ⟨roof h (2*m+1), keep_test_edge W (Nat.le_of_lt N)
      (.inl (.inl ⟨2*m,by omega,.inl ⟨pEq,rfl⟩⟩)),lower_closed P,?_⟩
    simp only [closedHalf,roof,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    omega
  · obtain ⟨m,_,mh,_,e,_⟩ := R
    obtain ⟨a,b⟩ := p
    simp only [NarrowRoomWall.swap,Prod.mk.injEq] at e
    unfold lower at P
    omega

theorem new_bridge_already_touched {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (P : lower p) (old : ¬C n p (swap p))
    (R : raw everywhere C (jets h) n p (swap p)) : meets (projected C) n p := by
  rcases R with ⟨u,f,_⟩|J
  · have e := (f.2.2.2 _).mpr rfl
    rcases lower_neighbors_exact_domain W (Nat.le_of_lt N) e P with c|⟨_,eq⟩
    · exact ⟨u,e,lower_closed P,c⟩
    · rw [eq] at e
      exact (old e).elim
  · exact lower_jet_source_touched W N P J

theorem lower_bridge_old {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p : P} (P : lower p) (E : C n p (swap p)) : meets (projected C) n p := by
  induction n with
  | zero =>
    have F := (W.seed _ _).mp E
    rcases F with D|D
    all_goals
      rcases D with ⟨i,hi,(⟨a,b⟩|⟨a,b⟩)⟩|⟨i,hi,a,b|b⟩
      all_goals
        rcases p with ⟨x,y⟩
        simp only [lower,NarrowRoomWall.swap,Prod.mk.injEq,roof,rear,rearRight,rearUp,
          Int.natCast_add,Int.natCast_one] at P a b
        omega
  | succ n ih =>
    have T : n<2*h := by omega
    have M : meets (projected C) n p := by
      by_cases b : C n p (swap p)
      · exact ih (Nat.le_of_lt T) b
      · rcases (bridge_crossing_update W T p).mp E with d|r
        · exact (b d).elim
        · exact new_bridge_already_touched W T P b r
    exact old_projected_monotone W T M

theorem lower_bridge_old_prev {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (P : lower p) (E : C (n+1) p (swap p)) : meets (projected C) n p := by
  by_cases b : C n p (swap p)
  · exact lower_bridge_old W (Nat.le_of_lt N) P b
  · rcases (bridge_crossing_update W N p).mp E with old|R
    · exact (b old).elim
    · exact new_bridge_already_touched W N P b R

theorem no_project_old_implies_no_old {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p : P} (P : lower p) (H : ¬meets (projected C) n p) : ¬meets C n p := by
  rintro ⟨q,E⟩
  rcases lower_neighbors_exact_domain W N E P with L|⟨_,rfl⟩
  · exact H ⟨q,E,lower_closed P,L⟩
  · exact H (lower_bridge_old W N P E)

theorem exact_fresh_projected {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p u : P) (Lp : lower p) :
    freshHead everywhere C n p u ↔ freshHead lower (projected C) n p u := by
  have complete (p : P) (P : lower p) (pos : 0<n)
      (H : ¬meets (projected C) (n-1) p) :
      ∀ q, C n p q → closedHalf q := by
    intro q E
    rcases lower_neighbors_exact_domain W N E P with L|⟨_,rfl⟩
    · exact L
    · have T : n-1<2*h := by omega
      have F : C ((n-1)+1) p (swap p) := by simpa only [show (n-1)+1=n by omega] using E
      exact (H (lower_bridge_old_prev W T P F)).elim
  constructor
  · intro E
    have noProject : ¬meets (projected C) (n-1) p := fun ⟨_,u,_,_⟩=>E.2.2.1 ⟨_,u⟩
    refine ⟨Lp,E.2.1,noProject,?_⟩
    intro q
    constructor
    · exact fun D=>(E.2.2.2 q).mp D.1
    · intro eq
      subst q
      have D := (E.2.2.2 u).mpr rfl
      exact ⟨D,lower_closed Lp,complete p Lp E.2.1 noProject u D⟩
  · intro E
    have N0 : n-1≤2*h := by omega
    refine ⟨True.intro,E.2.1,no_project_old_implies_no_old W N0 Lp E.2.2.1,?_⟩
    intro q
    constructor
    · intro D
      exact (E.2.2.2 q).mp ⟨D,lower_closed Lp,complete p Lp E.2.1 E.2.2.1 q D⟩
    · intro eq
      subst q
      exact ((E.2.2.2 u).mpr rfl).1

end Wider70FoldedExact

#print axioms Wider70FoldedExact.lower_bridge_old_prev
#print axioms Wider70FoldedExact.exact_fresh_projected

namespace Wider70FoldedExact
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom

theorem raw_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P) (c : closedHalf p) :
    raw everywhere C (jets h) n p q ↔ raw lower (projected C) (jets h) n p q := by
  constructor
  · rintro (⟨u,f,T⟩|J)
    · have l : lower p := by
        have diff := no_diagonal_fresh_head W N f
        unfold closedHalf at c
        unfold lower
        omega
      exact .inl ⟨u,(exact_fresh_projected W N p u l).mp f,T⟩
    · exact .inr J
  · rintro (⟨u,f,T⟩|J)
    · exact .inl ⟨u,(exact_fresh_projected W N p u f.1).mpr f,T⟩
    · exact .inr J

theorem raw_unit {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (R : raw everywhere C (jets h) n p q) : UnitMove p q := by
  rcases R with ⟨u,f,t⟩|J
  · exact turn_unit (unit_flip (shape_unit W N p u ((f.2.2.2 _).mpr rfl))) t
  · exact jets_unit J

theorem raw_opposite_remains_closed {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (a : closedHalf p) (b : closedHalf q) (R : raw everywhere C (jets h) n p q) :
    closedHalf (crossA p q) ∧ closedHalf (crossB p q) := by
  have unit := raw_unit W N R
  have noAxis : ¬(onAxis p ∧ onAxis q) := fun e=>raw_no_axis_pair W N R e.1 e.2
  simp only [closedHalf,crossA,crossB] at a b ⊢
  unfold UnitMove at unit
  unfold onAxis at noAxis
  omega

theorem candidate_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P)
    (a : closedHalf p) (b : closedHalf q) :
    candidate everywhere C (jets h) n p q ↔ candidate lower (projected C) (jets h) n p q := by
  constructor
  · rintro ⟨offer,old,cross⟩
    exact ⟨(raw_projected_exact W N p q a).mp offer,fun e=>old e.1,fun ⟨d,e⟩=>cross ⟨d,e.1⟩⟩
  · rintro ⟨fo,old,cross⟩
    have Ro := (raw_projected_exact W N p q a).mpr fo
    obtain ⟨f,g⟩ := raw_opposite_remains_closed W N a b Ro
    exact ⟨Ro,fun e=>old ⟨e,a,b⟩,fun ⟨d,e⟩=>cross ⟨d,e,f,g⟩⟩

theorem added_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P)
    (a : closedHalf p) (b : closedHalf q) :
    modelAdded everywhere C (jets h) n p q ↔ modelAdded lower (projected C) (jets h) n p q := by
  have clash (R : raw everywhere C (jets h) n p q) :
      meetsCross everywhere C (jets h) n p q ↔ meetsCross lower (projected C) (jets h) n p q := by
    obtain ⟨f,g⟩ := raw_opposite_remains_closed W N a b R
    simp only [meetsCross,candidate_projected_exact W N _ _ f g,
      candidate_projected_exact W N _ _ g f]
  constructor
  · rintro ⟨o,no⟩
    exact ⟨(candidate_projected_exact W N p q a b).mp o,fun c=>no ((clash o.1).mpr c)⟩
  · rintro ⟨o,no⟩
    have M := (candidate_projected_exact W N p q a b).mpr o
    exact ⟨M,fun c=>no ((clash M.1).mp c)⟩

structure FoldedShape (h : Nat) (F : History) : Prop where
  seed : ∀ p q, F 0 p q ↔ fixed h p q ∧ closedHalf p ∧ closedHalf q
  step : ∀ n, n<2*h → ∀ p q, F (n+1) p q ↔
    closedHalf p ∧ closedHalf q ∧ (F n p q ∨
      modelAdded lower F (jets h) n p q ∨ modelAdded lower F (jets h) n q p)

theorem exact_half_room_recurrence {h : Nat} {C : History} (W : Shape h C) :
    FoldedShape h (projected C) := by
  constructor
  · intro p q
    simp only [projected,W.seed]
  · intro n N p q
    constructor
    · rintro ⟨E,a,b⟩
      refine ⟨a,b,?_⟩
      rcases (W.step n N p q).mp E with old|(pq|qp)
      · exact .inl ⟨old,a,b⟩
      · exact .inr (.inl ((added_projected_exact W (Nat.le_of_lt N) p q a b).mp pq))
      · exact .inr (.inr ((added_projected_exact W (Nat.le_of_lt N) q p b a).mp qp))
    · rintro ⟨a,b,(old|pq|qp)⟩
      all_goals refine ⟨(W.step n N p q).mpr ?_,a,b⟩
      · exact .inl old.1
      · exact .inr (.inl ((added_projected_exact W (Nat.le_of_lt N) p q a b).mpr pq))
      · exact .inr (.inr ((added_projected_exact W (Nat.le_of_lt N) q p b a).mpr qp))

theorem exact_half_exhaustion_iff {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) :
    (∀ p u, ¬freshHead lower (projected C) n p u) ↔ empty C n := by
  constructor
  · intro half p u f
    by_cases l : lower p
    · exact half p u ((exact_fresh_projected W N p u l).mp f)
    · have neq := no_diagonal_fresh_head W N f
      have mirror := (fresh_has_distinct_mirror W N f).2
      have fromLeft : lower (swap p) := by
        unfold lower at l
        simp only [lower,NarrowRoomWall.swap]
        omega
      exact half _ _ ((exact_fresh_projected W N _ _ fromLeft).mp mirror)
  · intro full p u f
    exact full p u ((exact_fresh_projected W N p u f.1).mpr f)

#print axioms Wider70FoldedExact.raw_opposite_remains_closed
#print axioms Wider70FoldedExact.candidate_projected_exact
#print axioms Wider70FoldedExact.exact_half_room_recurrence
#print axioms Wider70FoldedExact.exact_half_exhaustion_iff
end Wider70FoldedExact
