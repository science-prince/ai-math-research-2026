import QuietTailV14

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

def ridge (n : Nat) : Int := 3*((n/2:Nat):Int) + 2*((n%2:Nat):Int)
def psum (p : P) : Int := p.1+p.2
def dx (n : Nat) (p : P) : Int := n-p.1
def ds (n : Nat) (p : P) : Int := ridge n-psum p

def pointWindow (K L : Int) (n : Nat) (p : P) : Prop :=
  dx n p ≤ K ∧ ds n p ≤ L

def edgeWindow (K L : Int) (n : Nat) (p q : P) : Prop :=
  dx n p+dx n q ≤ 2*K+1 ∧ ds n p+ds n q ≤ 2*L+2

theorem ridge_clock (n : Nat) :
    ridge (n+1)-ridge n = if n%2=0 then 2 else 1 := by
  unfold ridge
  split <;> omega

theorem ridge_inc (n : Nat) : 1 ≤ ridge (n+1)-ridge n := by
  rw [ridge_clock]
  split <;> omega

theorem edge_rewind {K L : Int} {n : Nat} {p q : P}
    (inNew : edgeWindow K L (n+1) p q) : edgeWindow K L n p q := by
  have mat := ridge_inc n
  simp only [edgeWindow,dx,ds] at *
  omega

theorem edge_window_flip {K L : Int} {n : Nat} {p q : P}
    (inside : edgeWindow K L n p q) : edgeWindow K L n q p := by
  unfold edgeWindow at *
  omega

theorem edge_window_cross {K L : Int} {n : Nat} {p q : P}
    (inside : edgeWindow K L n p q) : edgeWindow K L n (crossA p q) (crossB p q) := by
  simp only [edgeWindow,dx,ds,psum,crossA,crossB] at *
  omega

theorem window_source {K L : Int} {n : Nat} {p q : P}
    (unit : UnitMove p q) (speed : psum q-psum p ≤ ridge (n+1)-ridge n)
    (newEdge : edgeWindow K L (n+1) p q) : pointWindow K L n p := by
  have growth := ridge_inc n
  simp only [edgeWindow,pointWindow,dx,ds,UnitMove,psum] at *
  omega

theorem window_incident {K L : Int} {n : Nat} {p q : P}
    (P : pointWindow K L n p) (unit : UnitMove p q) : edgeWindow K L n p q := by
  simp only [pointWindow,edgeWindow,dx,ds,UnitMove,psum] at *
  omega

def bandOld (K L : Int) (G : History) : History :=
  fun n p q => edgeWindow K L n p q ∧ G n p q

def bandRaw (K L : Int) (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
  (pointWindow K L n p ∧ ∃ u, freshHead I G n p u ∧ turn u p q) ∨ J n p q

def bandCandidate (K L : Int) (I : P→Prop) (G : History) (J : Jets)
    (n : Nat) (p q : P) : Prop :=
  bandRaw K L I G J n p q ∧ ¬bandOld K L G n p q ∧
    ¬(diag p q ∧ bandOld K L G n (crossA p q) (crossB p q))

def bandAdded (K L : Int) (I : P→Prop) (G : History) (J : Jets)
    (n : Nat) (p q : P) : Prop :=
  bandCandidate K L I G J n p q ∧
    ¬(diag p q ∧ (bandCandidate K L I G J n (crossA p q) (crossB p q) ∨
      bandCandidate K L I G J n (crossB p q) (crossA p q)))

def OfferSpeed (I : P→Prop) (G : History) (n : Nat) : Prop :=
  ∀ p u q, freshHead I G n p u → turn u p q →
    UnitMove p q ∧ psum q-psum p ≤ ridge (n+1)-ridge n

theorem band_raw_exact {K L : Int} {I : P→Prop} {G : History} {J : Jets} {n : Nat}
    (speed : OfferSpeed I G n) (p q : P) (win : edgeWindow K L (n+1) p q) :
    raw I G J n p q ↔ bandRaw K L I G J n p q := by
  constructor
  · rintro (⟨u,H,T⟩|jet)
    · have V := speed p u q H T
      exact .inl ⟨window_source V.1 V.2 win,u,H,T⟩
    · exact .inr jet
  · rintro (⟨_,u,H,T⟩|jet)
    · exact .inl ⟨u,H,T⟩
    · exact .inr jet

theorem band_candidate_exact {K L : Int} {I : P→Prop} {G : History} {J : Jets} {n : Nat}
    (speed : OfferSpeed I G n) (p q : P) (win : edgeWindow K L (n+1) p q) :
    candidate I G J n p q ↔ bandCandidate K L I G J n p q := by
  simp only [candidate,bandCandidate,band_raw_exact speed p q win,bandOld,
    edge_rewind win,edge_window_cross (edge_rewind win),true_and]

theorem band_added_exact {K L : Int} {I : P→Prop} {G : History} {J : Jets} {n : Nat}
    (speed : OfferSpeed I G n) (p q : P) (win : edgeWindow K L (n+1) p q) :
    modelAdded I G J n p q ↔ bandAdded K L I G J n p q := by
  simp only [modelAdded,meetsCross,bandAdded,band_candidate_exact speed p q win,
    band_candidate_exact speed _ _ (edge_window_cross win),
    band_candidate_exact speed _ _ (edge_window_flip (edge_window_cross win))]

theorem normal_unit {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (E : normalRoom h C n p q) : UnitMove p q := by
  have ori := shape_unit W N (up h p) (up h q) E.1
  simp only [UnitMove,up] at *
  omega

theorem actual_offer_speed {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h) :
    OfferSpeed (core h) (normalRoom h C) n := by
  intro p u q head T
  have inc : normalRoom h C n p u := (head.2.2.2 u).mpr rfl
  have incoming := unit_flip (normal_unit W N inc)
  have U := turn_unit incoming T
  have F := (fresh_translate h (projected C) n p u).mp head
  have old := (exact_fresh_projected W N (up h p) (up h u) F.1).mpr F
  have prev := (old.2.2.2 _).mpr rfl
  have ne : up h u ≠ up h p := by
    intro eq
    rw [eq] at prev
    exact shape_no_loop W n N (up h p) prev
  have K := (live_clock_phase W N (up h p) (up h u) old).1
  have M := turn_switches_direction ne ((turn_up h u p q).mpr T)
  refine ⟨U,?_⟩
  rw [ridge_clock]
  split
  · simp only [psum,UnitMove] at *
    omega
  · rename_i mod
    have odd : n%2=1 := by omega
    have axis : ¬diag p q := by
      intro dg
      exact (M.mp ((diag_up h p q).mpr dg)) (K.mpr odd)
    simp only [psum,UnitMove,diag] at *
    omega

theorem band_incidence_exact {K L : Int} {G : History} {n : Nat} {p : P}
    (win : pointWindow K L n p)
    (unit : ∀ q, G n p q → UnitMove p q) (q : P) :
    bandOld K L G n p q ↔ G n p q :=
  ⟨And.right, fun e => ⟨window_incident win (unit q e),e⟩⟩

theorem band_head_exact {K L : Int} {I : P→Prop} {G : History} {n : Nat} {p u : P}
    (win : pointWindow K L n p) (unit : ∀ q, G n p q → UnitMove p q)
    (prev : ∀ q, G (n-1) p q → UnitMove p q) :
    freshHead I (bandOld K L G) n p u ↔ freshHead I G n p u := by
  have before : pointWindow K L (n-1) p := by
    by_cases zero : n=0
    · simpa [zero] using win
    · have grow := ridge_inc (n-1)
      have st : n-1+1=n := by omega
      rw [st] at grow
      simp only [pointWindow,dx,ds] at *
      omega
  simp only [freshHead,meets,single,band_incidence_exact win unit,band_incidence_exact before prev]

theorem normalized_band_step {K L : Int} {h n : Nat} {C : History}
    (W : Shape h C) (N : n<2*h) (p q : P) (win : edgeWindow K L (n+1) p q) :
    bandOld K L (normalRoom h C) (n+1) p q ↔
    cap h p ∧ cap h q ∧ (bandOld K L (normalRoom h C) n p q ∨
      bandAdded K L (core h) (normalRoom h C) flatJets n p q ∨
      bandAdded K L (core h) (normalRoom h C) flatJets n q p) := by
  have step := (normalized_autonomous_room W).step n N p q
  simpa only [bandOld,win,edge_rewind win,true_and,
    band_added_exact (actual_offer_speed W (Nat.le_of_lt N)) p q win,
    band_added_exact (actual_offer_speed W (Nat.le_of_lt N)) q p (edge_window_flip win)] using step

theorem actual_band_fresh {K L : Int} {h n : Nat} {C : History} {p u : P}
    (W : Shape h C) (N : n≤2*h) (win : pointWindow K L n p) :
    freshHead (core h) (bandOld K L (normalRoom h C)) n p u ↔
    freshHead (core h) (normalRoom h C) n p u :=
  band_head_exact win (fun _=>normal_unit W N) (fun _=>normal_unit W (by omega))

#print axioms Wider70MovingFront.ridge_clock
#print axioms Wider70MovingFront.window_source
#print axioms Wider70MovingFront.edge_window_cross
#print axioms Wider70MovingFront.band_added_exact
#print axioms Wider70MovingFront.actual_offer_speed
#print axioms Wider70MovingFront.band_head_exact
#print axioms Wider70MovingFront.normalized_band_step
#print axioms Wider70MovingFront.actual_band_fresh
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

def envelope (n : Nat) (p : P) : Prop := p.1 ≤ (n:Int) ∧ psum p ≤ ridge n

theorem guard_head_birth {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p u : P} (H : freshHead (core h) (normalRoom h C) (n+1) p u) :
    modelAdded (core h) (normalRoom h C) flatJets n u p := by
  have E := (H.2.2.2 u).mpr rfl
  have gu := ((normalized_autonomous_room W).step n N p u).mp E
  have lo := (fresh_translate h (projected C) (n+1) p u).mp H
  have F := (exact_fresh_projected W (by omega) _ _ lo.1).mpr lo
  have born := head_birth_from_reverse W N F
  apply (normal_added_iff W (Nat.le_of_lt N) u p gu.2.1 gu.1).mpr
  exact (added_projected_exact W (Nat.le_of_lt N) (up h u) (up h p) gu.2.1 gu.1).mp born

theorem jet_envelope {n : Nat} {p q : P} (J : flatJets n p q) :
    envelope (n+1) p ∧ envelope (n+1) q := by
  rcases J with ⟨m,_,time,rfl,rfl⟩
  simp only [envelope,psum,ridge]
  omega

theorem envelope_preserved {n : Nat} {p q : P}
    (E : envelope n p) (U : UnitMove p q)
    (speed : psum q-psum p ≤ ridge (n+1)-ridge n) :
    envelope (n+1) p ∧ envelope (n+1) q := by
  have inc := ridge_inc n
  simp only [envelope,UnitMove] at *
  omega

theorem actual_head_envelope {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p u : P} (F : freshHead (core h) (normalRoom h C) n p u) : envelope n p := by
  induction n generalizing p u with
  | zero => exact (Nat.lt_irrefl 0 F.2.1).elim
  | succ n IH =>
    have bound : n<2*h := by omega
    have R := (guard_head_birth W bound F).1.1
    rcases R with ⟨v,H,T⟩|jet
    · have M := actual_offer_speed W (Nat.le_of_lt bound) u v p H T
      exact (envelope_preserved (IH (Nat.le_of_lt bound) H) M.1 M.2).2
    · exact (jet_envelope jet).2

theorem actual_raw_envelope {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (R : raw (core h) (normalRoom h C) flatJets n p q) :
    envelope (n+1) p ∧ envelope (n+1) q := by
  rcases R with ⟨u,H,T⟩|J
  · have M := actual_offer_speed W N p u q H T
    exact envelope_preserved (actual_head_envelope W N H) M.1 M.2
  · exact jet_envelope J

theorem actual_dynamic_envelope {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (E : normalRoom h C n p q) (new : ¬normalRoom h C 0 p q) :
    envelope n p ∧ envelope n q := by
  induction n with
  | zero => exact (new E).elim
  | succ n IH =>
    have bound : n<2*h := by omega
    rcases ((normalized_autonomous_room W).step n bound p q).mp E with ⟨_,_,old|add|add⟩
    · have oldB := IH (Nat.le_of_lt bound) old
      have inc := ridge_inc n
      simp only [envelope] at *
      omega
    · exact actual_raw_envelope W (Nat.le_of_lt bound) add.1.1
    · exact And.symm (actual_raw_envelope W (Nat.le_of_lt bound) add.1.1)

theorem edge_depth_bound {K L : Int} {n : Nat} {p q : P}
    (win : edgeWindow K L n p q) (unit : UnitMove p q)
    (P : p.1≤(n:Int)) (Q : q.1≤(n:Int)) :
    p.1-p.2≤((n/2:Nat):Int)+L+2 ∧ q.1-q.2≤((n/2:Nat):Int)+L+2 := by
  simp only [edgeWindow,ds,psum,ridge,dx,UnitMove] at *
  omega

theorem band_cap_inactive {K L : Int} {h n : Nat} {p q : P}
    (win : edgeWindow K L n p q) (unit : UnitMove p q)
    (P : p.1≤(n:Int)) (Q : q.1≤(n:Int)) (slack : ((n/2:Nat):Int)+L+2<(h:Int)) :
    core h p ∧ core h q := by
  have B := edge_depth_bound win unit P Q
  unfold core
  omega

theorem band_x_range {K L : Int} {n : Nat} {p q : P}
    (win : edgeWindow K L n p q) (unit : UnitMove p q) :
    (n:Int)-K-1≤p.1 ∧ (n:Int)-K-1≤q.1 := by
  simp only [edgeWindow,dx,UnitMove] at *
  omega

def infiniteLedge (p q : P) : Prop :=
  q.1=p.1+1 ∧ p.2=(p.1+1)/2 ∧ q.2=(q.1+1)/2

theorem ledge_iff {p q : P} (nonneg : 0≤p.1) :
    infiniteLedge p q ↔ ∃ i:Nat, p=flatRoof i ∧ q=flatRoof (i+1) := by
  constructor
  · rintro ⟨x,y,z⟩
    refine ⟨p.1.toNat,Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩
    all_goals simp only [flatRoof,Int.toNat_of_nonneg nonneg]
    all_goals omega
  · rintro ⟨i,rfl,rfl⟩
    simp only [infiniteLedge,flatRoof]
    exact ⟨by omega,trivial,trivial⟩

theorem rear_sum {p q : P} (R : ∃ i:Nat,p=flatRear i ∧ (q=flatRight i ∨ q=flatUp i)) :
    psum p+psum q=(-1:Int) := by
  rcases R with ⟨i,rfl,rfl|rfl⟩ <;> simp only [psum,flatRear,flatRight,flatUp] <;> omega

theorem band_walls_are_ledge {K L : Int} {n : Nat} {p q : P}
    (win : edgeWindow K L n p q) (unit : UnitMove p q)
    (farX : K+1≤(n:Int)) (farS : L+2≤ridge n) :
    flatWalls p q ↔ infiniteLedge p q ∨ infiniteLedge q p := by
  have X := band_x_range win unit
  have Lp : 0≤p.1 := by omega
  have Lq : 0≤q.1 := by omega
  have F (r s : P) (Z : psum r+psum s=psum p+psum q)
      (nn : 0≤r.1) : flatDirect r s ↔ infiniteLedge r s := by
    unfold flatDirect
    rw [←ledge_iff nn]
    constructor
    · rintro (yes|rear)
      · exact yes
      · have S := rear_sum rear
        have a := win.2
        unfold ds at a
        exfalso
        omega
    · exact Or.inl
  unfold flatWalls
  rw [F p q rfl Lp, F q p (by omega) Lq]

def shiftTwo (p : P) : P := (p.1+2,p.2+1)

theorem ledge_shift (p q : P) : infiniteLedge (shiftTwo p) (shiftTwo q) ↔ infiniteLedge p q := by
  simp only [infiniteLedge,shiftTwo]
  omega

theorem band_clock_shift {K L : Int} {n : Nat} {p q : P} :
    edgeWindow K L (n+2) (shiftTwo p) (shiftTwo q) ↔ edgeWindow K L n p q := by
  simp only [edgeWindow,shiftTwo,dx,ds,ridge,psum]
  omega

#print axioms Wider70MovingFront.guard_head_birth
#print axioms Wider70MovingFront.actual_head_envelope
#print axioms Wider70MovingFront.actual_dynamic_envelope
#print axioms Wider70MovingFront.band_cap_inactive
#print axioms Wider70MovingFront.band_walls_are_ledge
#print axioms Wider70MovingFront.ledge_shift
#print axioms Wider70MovingFront.band_clock_shift
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

def backTwo (p : P) : P := (p.1-2,p.2-1)

theorem shift_back (p : P) : shiftTwo (backTwo p)=p := by
  exact Prod.ext (by change p.1-2+2=p.1; omega) (by change p.2-1+1=p.2; omega)

theorem back_shift (p : P) : backTwo (shiftTwo p)=p := by
  exact Prod.ext (by change p.1+2-2=p.1; omega) (by change p.2+1-1=p.2; omega)

theorem shift_injective {p q : P} (e : shiftTwo p=shiftTwo q) : p=q := by
  simpa only [back_shift] using congrArg backTwo e

theorem shift_turn (u p q : P) : turn (shiftTwo u) (shiftTwo p) (shiftTwo q) ↔ turn u p q := by
  have D (a b : P) : dxdy (shiftTwo a) (shiftTwo b)=dxdy a b :=
    Prod.ext (by simp only [shiftTwo,dxdy]; omega) (by simp only [shiftTwo,dxdy]; omega)
  simp only [turn,D]

theorem shift_diag (p q : P) : diag (shiftTwo p) (shiftTwo q) ↔ diag p q := by
  simp only [diag,shiftTwo]
  omega

theorem shift_crossA (p q : P) : crossA (shiftTwo p) (shiftTwo q)=shiftTwo (crossA p q) := rfl
theorem shift_crossB (p q : P) : crossB (shiftTwo p) (shiftTwo q)=shiftTwo (crossB p q) := rfl

theorem shift_point {K L : Int} {n : Nat} {p : P} :
    pointWindow K L (n+2) (shiftTwo p) ↔ pointWindow K L n p := by
  simp only [pointWindow,shiftTwo,dx,ds,ridge,psum]
  omega

theorem shift_cap (h : Nat) (p : P) : cap (h+1) (shiftTwo p) ↔ cap h p := by
  simp only [cap,shiftTwo]
  omega

theorem shift_core (h : Nat) (p : P) : core (h+1) (shiftTwo p) ↔ core h p := by
  simp only [core,shiftTwo]
  omega

theorem shift_rim (h : Nat) (p : P) : rim (h+1) (shiftTwo p) ↔ rim h p := by
  simp only [rim,shiftTwo]
  omega

theorem shift_unit (p q : P) : UnitMove (shiftTwo p) (shiftTwo q) ↔ UnitMove p q := by
  simp only [UnitMove,shiftTwo]
  omega

theorem shift_jets {n : Nat} (N : 2≤n) (p q : P) :
    flatJets (n+2) (shiftTwo p) (shiftTwo q) ↔ flatJets n p q := by
  constructor
  · rintro ⟨m,_,clock,P,Q⟩
    refine ⟨m-1,by omega,by omega,?_ ,?_⟩
    · have P1 := congrArg Prod.fst P
      have P2 := congrArg Prod.snd P
      simp only [shiftTwo] at P1 P2
      exact Prod.ext (by change p.1=2*((m-1:Nat):Int); omega)
        (by change p.2=((m-1:Nat):Int); omega)
    · have Q1 := congrArg Prod.fst Q
      have Q2 := congrArg Prod.snd Q
      simp only [shiftTwo] at Q1 Q2
      exact Prod.ext (by change q.1=2*((m-1:Nat):Int)+1; omega)
        (by change q.2=((m-1:Nat):Int)-1; omega)
  · rintro ⟨m,M,clock,rfl,rfl⟩
    refine ⟨m+1,by omega,by omega,?_ ,?_⟩
    all_goals apply Prod.ext <;> simp only [shiftTwo] <;> omega

def ShiftEdges (K L : Int) (A B : History) (n : Nat) : Prop :=
  ∀ p q, edgeWindow K L n p q → (A n p q ↔ B (n+2) (shiftTwo p) (shiftTwo q))

def ShiftHeads (K L : Int) (I J : P→Prop) (A B : History) (n : Nat) : Prop :=
  ∀ p u, pointWindow K L n p →
    (freshHead I A n p u ↔ freshHead J B (n+2) (shiftTwo p) (shiftTwo u))

theorem shift_bandRaw {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (heads : ShiftHeads K L (core h) (core (h+1)) A B n) (p q : P) :
    bandRaw K L (core h) A flatJets n p q ↔
    bandRaw K L (core (h+1)) B flatJets (n+2) (shiftTwo p) (shiftTwo q) := by
  constructor
  · rintro (⟨P,u,F,T⟩|J)
    · exact Or.inl ⟨shift_point.mpr P,shiftTwo u,(heads p u P).mp F,(shift_turn u p q).mpr T⟩
    · exact Or.inr ((shift_jets H p q).mpr J)
  · rintro (⟨PS,v,F,T⟩|J)
    · have P : pointWindow K L n p := shift_point.mp PS
      refine Or.inl ⟨P,backTwo v,?_ ,?_⟩
      · exact (heads p (backTwo v) P).mpr (by simpa only [shift_back] using F)
      · exact (shift_turn (backTwo v) p q).mp (by simpa only [shift_back] using T)
    · exact Or.inr ((shift_jets H p q).mp J)

theorem shift_bandOld {K L : Int} {n : Nat} {A B : History} (old : ShiftEdges K L A B n)
    (p q : P) :
    bandOld K L A n p q ↔ bandOld K L B (n+2) (shiftTwo p) (shiftTwo q) := by
  unfold bandOld
  rw [band_clock_shift]
  constructor
  · exact fun ⟨W,E⟩=>⟨W,(old p q W).mp E⟩
  · exact fun ⟨W,E⟩=>⟨W,(old p q W).mpr E⟩

theorem shift_bandCandidates {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (old : ShiftEdges K L A B n) (heads : ShiftHeads K L (core h) (core (h+1)) A B n) (p q : P) :
    bandCandidate K L (core h) A flatJets n p q ↔
    bandCandidate K L (core (h+1)) B flatJets (n+2) (shiftTwo p) (shiftTwo q) := by
  simp only [bandCandidate,shift_diag,shift_crossA,shift_crossB,
    ←shift_bandRaw H heads,←shift_bandOld old]

theorem shift_bandOffers {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (old : ShiftEdges K L A B n) (heads : ShiftHeads K L (core h) (core (h+1)) A B n) (p q : P) :
    bandAdded K L (core h) A flatJets n p q ↔
    bandAdded K L (core (h+1)) B flatJets (n+2) (shiftTwo p) (shiftTwo q) := by
  simp only [bandAdded,shift_diag,shift_crossA,shift_crossB,←shift_bandCandidates H old heads]

theorem shift_edges_step {K L : Int} {h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+1) D) (N : n<2*h) (H : 2≤n)
    (old : ShiftEdges K L (normalRoom h C) (normalRoom (h+1) D) n)
    (heads : ShiftHeads K L (core h) (core (h+1)) (normalRoom h C) (normalRoom (h+1) D) n) :
    ShiftEdges K L (normalRoom h C) (normalRoom (h+1) D) (n+1) := by
  intro p q win
  have x : edgeWindow K L ((n+1)+2) (shiftTwo p) (shiftTwo q) := band_clock_shift.mpr win
  have y : edgeWindow K L ((n+2)+1) (shiftTwo p) (shiftTwo q) := by
    have eq : n+2+1=n+1+2 := by omega
    simpa only [eq] using x
  have A0 := normalized_band_step A N p q win
  have B0 := normalized_band_step B (show n+2<2*(h+1) by omega) (shiftTwo p) (shiftTwo q) y
  have eq : n+2+1=n+1+2 := by omega
  rw [eq] at B0
  rw [←shift_cap h p,←shift_cap h q,shift_bandOld old p q,shift_bandOffers H old heads p q,
    shift_bandOffers H old heads q p] at A0
  have both := A0.trans B0.symm
  simpa only [bandOld,win,x,true_and] using both

theorem shift_head_at {K L : Int} {h n : Nat} {A B : History} (N : 0<n)
    (old : ShiftEdges K L A B (n-1)) (curr : ShiftEdges K L A B n)
    (unitA : ∀ i p q, A i p q → UnitMove p q) (unitB : ∀ i p q, B i p q → UnitMove p q) :
    ShiftHeads K L (core h) (core (h+1)) A B n := by
  intro p u win
  have Before : pointWindow K L (n-1) p := by
    have grow := ridge_inc (n-1)
    have eq : n-1+1=n := by omega
    rw [eq] at grow
    simp only [pointWindow,dx,ds] at *
    omega
  have rel (i : Nat) (E : ShiftEdges K L A B i) (Pw : pointWindow K L i p) (q : P) :
      A i p q ↔ B (i+2) (shiftTwo p) (shiftTwo q) := by
    constructor
    · intro Lh
      exact (E p q (window_incident Pw (unitA i p q Lh))).mp Lh
    · intro Rh
      exact (E p q (window_incident Pw ((shift_unit p q).mp (unitB _ _ _ Rh)))).mpr Rh
  have time : n-1+2=n+2-1 := by omega
  have prev (q : P) := rel (n-1) old Before q
  simp only [time] at prev
  have touched : meets A (n-1) p ↔ meets B (n+2-1) (shiftTwo p) := by
    constructor
    · rintro ⟨v,hh⟩
      exact ⟨shiftTwo v,(prev v).mp hh⟩
    · rintro ⟨v,hh⟩
      refine ⟨backTwo v,(prev (backTwo v)).mpr ?_⟩
      simpa only [shift_back] using hh
  have singleShift : single A n p u ↔ single B (n+2) (shiftTwo p) (shiftTwo u) := by
    constructor
    · intro R v
      constructor
      · intro F
        have r := congrArg shiftTwo ((R (backTwo v)).mp ((rel n curr win (backTwo v)).mpr (by simpa only [shift_back] using F)))
        simpa only [shift_back] using r
      · rintro rfl
        exact (rel n curr win u).mp ((R u).mpr rfl)
    · intro R v
      constructor
      · intro F
        exact shift_injective ((R (shiftTwo v)).mp ((rel n curr win v).mp F))
      · intro same
        exact (rel n curr win v).mpr ((R (shiftTwo v)).mpr (congrArg shiftTwo same))
  simp only [freshHead,shift_core,touched,singleShift]
  have np : 0<n+2 := by omega
  simp [N,np]

#print axioms Wider70MovingFront.shift_jets
#print axioms Wider70MovingFront.shift_bandOffers
#print axioms Wider70MovingFront.shift_edges_step
#print axioms Wider70MovingFront.shift_head_at
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

variable (k : Nat)

def shiftSpan (p : P) : P := (p.1+2*(k:Int),p.2+(k:Int))
def backSpan (p : P) : P := (p.1-2*(k:Int),p.2-(k:Int))

theorem span_back (p : P) : shiftSpan k (backSpan k p)=p := by
  exact Prod.ext (by change p.1-2*(k:Int)+2*(k:Int)=p.1; omega) (by change p.2-(k:Int)+(k:Int)=p.2; omega)

theorem back_span (p : P) : backSpan k (shiftSpan k p)=p := by
  exact Prod.ext (by change p.1+2*(k:Int)-2*(k:Int)=p.1; omega) (by change p.2+(k:Int)-(k:Int)=p.2; omega)

theorem span_injective {p q : P} (e : shiftSpan k p=shiftSpan k q) : p=q := by
  simpa only [back_span] using congrArg (backSpan k) e

theorem span_turn (u p q : P) : turn (shiftSpan k u) (shiftSpan k p) (shiftSpan k q) ↔ turn u p q := by
  have D (a b : P) : dxdy (shiftSpan k a) (shiftSpan k b)=dxdy a b :=
    Prod.ext (by simp only [shiftSpan,dxdy]; omega) (by simp only [shiftSpan,dxdy]; omega)
  simp only [turn,D]

theorem span_diag (p q : P) : diag (shiftSpan k p) (shiftSpan k q) ↔ diag p q := by
  simp only [diag,shiftSpan]
  omega

theorem span_crossA (p q : P) : crossA (shiftSpan k p) (shiftSpan k q)=shiftSpan k (crossA p q) := rfl
theorem span_crossB (p q : P) : crossB (shiftSpan k p) (shiftSpan k q)=shiftSpan k (crossB p q) := rfl

theorem span_point {K L : Int} {n : Nat} {p : P} :
    pointWindow K L (n+2*k) (shiftSpan k p) ↔ pointWindow K L n p := by
  simp only [pointWindow,shiftSpan,dx,ds,ridge,psum]
  omega

theorem span_edge_window {K L : Int} {n : Nat} {p q : P} :
    edgeWindow K L (n+2*k) (shiftSpan k p) (shiftSpan k q) ↔ edgeWindow K L n p q := by
  simp only [edgeWindow,shiftSpan,dx,ds,ridge,psum]
  omega

theorem span_cap (h : Nat) (p : P) : cap (h+k) (shiftSpan k p) ↔ cap h p := by
  simp only [cap,shiftSpan]
  omega

theorem span_core (h : Nat) (p : P) : core (h+k) (shiftSpan k p) ↔ core h p := by
  simp only [core,shiftSpan]
  omega

theorem span_rim (h : Nat) (p : P) : rim (h+k) (shiftSpan k p) ↔ rim h p := by
  simp only [rim,shiftSpan]
  omega

theorem span_unit (p q : P) : UnitMove (shiftSpan k p) (shiftSpan k q) ↔ UnitMove p q := by
  simp only [UnitMove,shiftSpan]
  omega

theorem span_jets {n : Nat} (N : 2≤n) (p q : P) :
    flatJets (n+2*k) (shiftSpan k p) (shiftSpan k q) ↔ flatJets n p q := by
  constructor
  · rintro ⟨m,_,clock,P,Q⟩
    refine ⟨m-k,by omega,by omega,?_ ,?_⟩
    · have P1 := congrArg Prod.fst P
      have P2 := congrArg Prod.snd P
      simp only [shiftSpan] at P1 P2
      exact Prod.ext (by change p.1=2*((m-k:Nat):Int); omega)
        (by change p.2=((m-k:Nat):Int); omega)
    · have Q1 := congrArg Prod.fst Q
      have Q2 := congrArg Prod.snd Q
      simp only [shiftSpan] at Q1 Q2
      exact Prod.ext (by change q.1=2*((m-k:Nat):Int)+1; omega)
        (by change q.2=((m-k:Nat):Int)-1; omega)
  · rintro ⟨m,M,clock,rfl,rfl⟩
    refine ⟨m+k,by omega,by omega,?_ ,?_⟩
    all_goals apply Prod.ext <;> simp only [shiftSpan] <;> omega

def ShiftSpanEdges (K L : Int) (A B : History) (n : Nat) : Prop :=
  ∀ p q, edgeWindow K L n p q → (A n p q ↔ B (n+2*k) (shiftSpan k p) (shiftSpan k q))

def ShiftSpanHeads (K L : Int) (I J : P→Prop) (A B : History) (n : Nat) : Prop :=
  ∀ p u, pointWindow K L n p →
    (freshHead I A n p u ↔ freshHead J B (n+2*k) (shiftSpan k p) (shiftSpan k u))

theorem span_bandRaw {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (heads : ShiftSpanHeads k K L (core h) (core (h+k)) A B n) (p q : P) :
    bandRaw K L (core h) A flatJets n p q ↔
    bandRaw K L (core (h+k)) B flatJets (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  constructor
  · rintro (⟨P,u,F,T⟩|J)
    · exact Or.inl ⟨(span_point k).mpr P,shiftSpan k u,(heads p u P).mp F,(span_turn k u p q).mpr T⟩
    · exact Or.inr ((span_jets k H p q).mpr J)
  · rintro (⟨PS,v,F,T⟩|J)
    · have P : pointWindow K L n p := (span_point k).mp PS
      refine Or.inl ⟨P,backSpan k v,?_ ,?_⟩
      · exact (heads p (backSpan k v) P).mpr (by simpa only [span_back] using F)
      · exact (span_turn k (backSpan k v) p q).mp (by simpa only [span_back] using T)
    · exact Or.inr ((span_jets k H p q).mp J)

theorem span_bandOld {K L : Int} {n : Nat} {A B : History} (old : ShiftSpanEdges k K L A B n)
    (p q : P) :
    bandOld K L A n p q ↔ bandOld K L B (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  unfold bandOld
  rw [span_edge_window]
  constructor
  · exact fun ⟨W,E⟩=>⟨W,(old p q W).mp E⟩
  · exact fun ⟨W,E⟩=>⟨W,(old p q W).mpr E⟩

theorem span_bandCandidates {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (old : ShiftSpanEdges k K L A B n) (heads : ShiftSpanHeads k K L (core h) (core (h+k)) A B n) (p q : P) :
    bandCandidate K L (core h) A flatJets n p q ↔
    bandCandidate K L (core (h+k)) B flatJets (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  simp only [bandCandidate,span_diag,span_crossA,span_crossB,
    ←span_bandRaw k H heads,←span_bandOld k old]

theorem span_bandOffers {K L : Int} {h n : Nat} {A B : History} (H : 2≤n)
    (old : ShiftSpanEdges k K L A B n) (heads : ShiftSpanHeads k K L (core h) (core (h+k)) A B n) (p q : P) :
    bandAdded K L (core h) A flatJets n p q ↔
    bandAdded K L (core (h+k)) B flatJets (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  simp only [bandAdded,span_diag,span_crossA,span_crossB,←span_bandCandidates k H old heads]

theorem span_edges_step {K L : Int} {h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (N : n<2*h) (H : 2≤n)
    (old : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n)
    (heads : ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) n) :
    ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+1) := by
  intro p q win
  have x : edgeWindow K L ((n+1)+2*k) (shiftSpan k p) (shiftSpan k q) := (span_edge_window k).mpr win
  have y : edgeWindow K L ((n+2*k)+1) (shiftSpan k p) (shiftSpan k q) := by
    have eq : n+2*k+1=n+1+2*k := by omega
    simpa only [eq] using x
  have A0 := normalized_band_step A N p q win
  have B0 := normalized_band_step B (show n+2*k<2*(h+k) by omega) (shiftSpan k p) (shiftSpan k q) y
  have eq : n+2*k+1=n+1+2*k := by omega
  rw [eq] at B0
  rw [←span_cap k h p,←span_cap k h q,span_bandOld k old p q,span_bandOffers k H old heads p q,
    span_bandOffers k H old heads q p] at A0
  have both := A0.trans B0.symm
  simpa only [bandOld,win,x,true_and] using both

theorem span_head_at {K L : Int} {h n : Nat} {A B : History} (N : 0<n)
    (old : ShiftSpanEdges k K L A B (n-1)) (curr : ShiftSpanEdges k K L A B n)
    (unitA : ∀ i≤n, ∀ p q, A i p q → UnitMove p q)
    (unitB : ∀ i≤n+2*k, ∀ p q, B i p q → UnitMove p q) :
    ShiftSpanHeads k K L (core h) (core (h+k)) A B n := by
  intro p u win
  have Before : pointWindow K L (n-1) p := by
    have grow := ridge_inc (n-1)
    have eq : n-1+1=n := by omega
    rw [eq] at grow
    simp only [pointWindow,dx,ds] at *
    omega
  have rel (i : Nat) (small : i≤n) (E : ShiftSpanEdges k K L A B i) (Pw : pointWindow K L i p) (q : P) :
      A i p q ↔ B (i+2*k) (shiftSpan k p) (shiftSpan k q) := by
    constructor
    · intro Lh
      exact (E p q (window_incident Pw (unitA i small p q Lh))).mp Lh
    · intro Rh
      exact (E p q (window_incident Pw ((span_unit k p q).mp (unitB _ (by omega) _ _ Rh)))).mpr Rh
  have time : n-1+2*k=n+2*k-1 := by omega
  have prev (q : P) := rel (n-1) (by omega) old Before q
  simp only [time] at prev
  have touched : meets A (n-1) p ↔ meets B (n+2*k-1) (shiftSpan k p) := by
    constructor
    · rintro ⟨v,hh⟩
      exact ⟨shiftSpan k v,(prev v).mp hh⟩
    · rintro ⟨v,hh⟩
      refine ⟨backSpan k v,(prev (backSpan k v)).mpr ?_⟩
      simpa only [span_back] using hh
  have singleShift : single A n p u ↔ single B (n+2*k) (shiftSpan k p) (shiftSpan k u) := by
    constructor
    · intro R v
      constructor
      · intro F
        have r := congrArg (shiftSpan k) ((R (backSpan k v)).mp ((rel n (by omega) curr win (backSpan k v)).mpr (by simpa only [span_back] using F)))
        simpa only [span_back] using r
      · rintro rfl
        exact (rel n (by omega) curr win u).mp ((R u).mpr rfl)
    · intro R v
      constructor
      · intro F
        exact span_injective k ((R (shiftSpan k v)).mp ((rel n (by omega) curr win v).mp F))
      · intro same
        exact (rel n (by omega) curr win v).mpr ((R (shiftSpan k v)).mpr (congrArg (shiftSpan k) same))
  simp only [freshHead,span_core,touched,singleShift]
  have np : 0<n+2*k := by omega
  simp [N,np]

theorem span_actual_step {K L : Int} {h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (N : n<2*h) (H : 2≤n)
    (prev : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n-1))
    (old : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n) :
    ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+1) ∧
    ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) (n+1) := by
  have heads := span_head_at k (h:=h) (show 0<n by omega) prev old
    (fun i t p q=>normal_unit A (by omega : i≤2*h) (p:=p) (q:=q))
    (fun i t p q=>normal_unit B (by omega : i≤2*(h+k)) (p:=p) (q:=q))
  have next := span_edges_step k A B N H old heads
  have eq : n+1-1=n := by omega
  have last : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+1-1) := by
    simpa only [eq] using old
  exact ⟨next,span_head_at k (h:=h) (show 0<n+1 by omega) last next
    (fun i t p q=>normal_unit A (by omega : i≤2*h) (p:=p) (q:=q))
    (fun i t p q=>normal_unit B (by omega : i≤2*(h+k)) (p:=p) (q:=q))⟩

theorem span_actual_travel {K L : Int} {h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (H : 2≤n)
    (prev : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n-1))
    (old : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n) :
    ∀ j, n+j≤2*h →
      ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+j) ∧
      ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) (n+j) := by
  have both : ∀ j, n+j≤2*h →
      ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+j-1) ∧
      ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+j) := by
    intro j
    induction j with
    | zero => intro _; simpa only [Nat.add_zero] using And.intro prev old
    | succ j ih =>
      intro limit
      obtain ⟨pl,now⟩ := ih (by omega)
      have next := span_actual_step k A B (show n+j<2*h by omega) (show 2≤n+j by omega) pl now
      have res1 : n+j.succ-1=n+j := by omega
      have res2 : n+j.succ=n+j+1 := by omega
      rw [res1,res2]
      exact ⟨now,next.1⟩
  intro j limit
  obtain ⟨previous,current⟩ := both j limit
  refine ⟨current,span_head_at k (h:=h) (show 0<n+j by omega) previous current ?_ ?_⟩
  · exact fun i t p q=>normal_unit A (by omega : i≤2*h) (p:=p) (q:=q)
  · exact fun i t p q=>normal_unit B (by omega : i≤2*(h+k)) (p:=p) (q:=q)

theorem span_actual_travel_of_heads {K L : Int} {h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (H : 2≤n)
    (old : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n)
    (heads : ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) n) :
    ∀ j, n+j≤2*h →
      ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+j) ∧
      ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) (n+j) := by
  intro j limit
  cases j with
  | zero => simpa only [Nat.add_zero] using And.intro old heads
  | succ j =>
    have next := span_edges_step k A B (show n<2*h by omega) H old heads
    have eq1 : n+1-1=n := by omega
    have eq2 : n+1+j=n+j.succ := by omega
    have last : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) (n+1-1) := by
      simpa only [eq1] using old
    have passed := span_actual_travel k A B (show 2≤n+1 by omega) last next j (by omega)
    rw [eq2] at passed
    exact passed

#print axioms Wider70MovingFront.span_actual_travel_of_heads

#print axioms Wider70MovingFront.span_actual_travel

#print axioms Wider70MovingFront.span_actual_step
#print axioms Wider70MovingFront.span_jets
#print axioms Wider70MovingFront.span_head_at
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

def clockBox (n : Nat) (p : P) : Prop :=
  -(n:Int)≤p.1 ∧ p.1≤(n:Int) ∧ -(n:Int)≤p.2 ∧ p.2≤(n:Int)

theorem box_mono {m n : Nat} {p : P} (h : m≤n) (pM : clockBox m p) : clockBox n p := by
  unfold clockBox at *
  omega

theorem box_unit {n : Nat} {p q : P} (b : clockBox n p) (u : UnitMove p q) : clockBox (n+1) q := by
  unfold clockBox UnitMove at *
  omega

theorem box_cross {n : Nat} {p q : P} (a : clockBox n p) (b : clockBox n q) :
    clockBox n (crossA p q) ∧ clockBox n (crossB p q) := by
  exact ⟨⟨b.1,b.2.1,a.2.2.1,a.2.2.2⟩,⟨a.1,a.2.1,b.2.2.1,b.2.2.2⟩⟩

theorem box_jet {n : Nat} {p q : P} (a : flatJets n p q) :
    clockBox (n+1) p ∧ clockBox (n+1) q := by
  rcases a with ⟨m,_,eq,rfl,rfl⟩
  unfold clockBox
  omega

theorem actual_head_box {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p u : P} (F : freshHead (core h) (normalRoom h C) n p u) : clockBox n p := by
  induction n generalizing p u with
  | zero => exact (Nat.lt_irrefl 0 F.2.1).elim
  | succ n IH =>
    have bound : n<2*h := by omega
    rcases (guard_head_birth W bound F).1.1 with ⟨v,old,T⟩|jet
    · have unit := (actual_offer_speed W (Nat.le_of_lt bound) u v p old T).1
      exact box_unit (IH (Nat.le_of_lt bound) old) unit
    · exact (box_jet jet).2

theorem actual_raw_box {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (F : raw (core h) (normalRoom h C) flatJets n p q) :
    clockBox (n+1) p ∧ clockBox (n+1) q := by
  rcases F with ⟨u,old,T⟩|jet
  · have M := actual_head_box W N old
    have U := (actual_offer_speed W N p u q old T).1
    exact ⟨box_mono (by omega) M,box_unit M U⟩
  · exact box_jet jet

theorem actual_dynamic_box {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (E : normalRoom h C n p q) (notSeed : ¬normalRoom h C 0 p q) :
    clockBox n p ∧ clockBox n q := by
  induction n with
  | zero => exact (notSeed E).elim
  | succ n IH =>
    have b : n<2*h := by omega
    rcases ((normalized_autonomous_room W).step n b p q).mp E with ⟨_,_,old|new|new⟩
    · have M := IH (Nat.le_of_lt b) old
      exact ⟨box_mono (by omega) M.1,box_mono (by omega) M.2⟩
    · exact actual_raw_box W (Nat.le_of_lt b) new.1.1
    · exact And.symm (actual_raw_box W (Nat.le_of_lt b) new.1.1)

theorem box_core {h n : Nat} {p : P} (H : 2*n<h) (M : clockBox n p) : core h p := by
  unfold clockBox at M
  unfold core
  omega

theorem core_cap {h : Nat} {p : P} (E : core h p) : cap h p := Int.le_of_lt E
theorem core_no_rim {h : Nat} {p : P} (E : core h p) : ¬rim h p := Int.ne_of_lt E

theorem normal_seed_persist {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (E : normalRoom h C 0 p q) : normalRoom h C n p q := by
  induction n with
  | zero => exact E
  | succ n IH =>
    have o := IH (by omega)
    exact ((normalized_autonomous_room W).step n (by omega) p q).mpr ⟨o.2.1,o.2.2,.inl o⟩

def DynEq (A B : History) (n : Nat) : Prop :=
  ∀ p q, (A n p q ∧ ¬A 0 p q) ↔ (B n p q ∧ ¬B 0 p q)

theorem prefix_seed_in_box {h g R : Nat} {C D : History}
    (C0 : Shape h C) (D0 : Shape g D) (Ch : 2*R<h) (Dh : 2*R<g) {p q : P}
    (P : clockBox R p) (Q : clockBox R q) :
    normalRoom h C 0 p q ↔ normalRoom g D 0 p q := by
  rw [(normalized_autonomous_room C0).seed, (normalized_autonomous_room D0).seed]
  have a : core h p := box_core Ch P
  have b : core h q := box_core Ch Q
  have c : core g p := box_core Dh P
  have d : core g q := box_core Dh Q
  simp only [core_cap a,core_cap b,core_cap c,core_cap d,core_no_rim a,core_no_rim c,false_and,
    not_false_eq_true,true_and]

theorem prefix_old_in_box {h g R n : Nat} {C D : History}
    (C0 : Shape h C) (D0 : Shape g D) (Ch : 2*R<h) (Dh : 2*R<g)
    (kC : n≤2*h) (kD : n≤2*g) (eq : DynEq (normalRoom h C) (normalRoom g D) n) {p q : P}
    (P : clockBox R p) (Q : clockBox R q) :
    normalRoom h C n p q ↔ normalRoom g D n p q := by
  classical
  have S := prefix_seed_in_box C0 D0 Ch Dh P Q
  constructor
  · intro Cn
    by_cases Cseed : normalRoom h C 0 p q
    · exact normal_seed_persist D0 kD (S.mp Cseed)
    · exact ((eq p q).mp ⟨Cn,Cseed⟩).1
  · intro Dn
    by_cases Dseed : normalRoom g D 0 p q
    · exact normal_seed_persist C0 kC (S.mpr Dseed)
    · exact ((eq p q).mpr ⟨Dn,Dseed⟩).1

theorem prefix_heads_eq {h g R n : Nat} {C D : History}
    (C0 : Shape h C) (D0 : Shape g D) (Ch : 2*R<h) (Dh : 2*R<g)
    (kC : n≤2*h) (kD : n≤2*g) (bR : n+1≤R)
    (now : DynEq (normalRoom h C) (normalRoom g D) n)
    (old : DynEq (normalRoom h C) (normalRoom g D) (n-1)) (p u : P) :
    freshHead (core h) (normalRoom h C) n p u ↔ freshHead (core g) (normalRoom g D) n p u := by
  classical
  by_cases px : clockBox n p
  · have boxP := box_mono (show n≤R by omega) px
    have lC := box_core Ch boxP
    have lD := box_core Dh boxP
    have atSnap (i : Nat) (iC : i≤2*h) (iD : i≤2*g) (e : DynEq (normalRoom h C) (normalRoom g D) i)
        (q : P) : normalRoom h C i p q ↔ normalRoom g D i p q := by
      constructor
      · intro v
        have near := box_mono bR (box_unit px (normal_unit C0 iC v))
        exact (prefix_old_in_box C0 D0 Ch Dh iC iD e boxP near).mp v
      · intro v
        have near := box_mono bR (box_unit px (normal_unit D0 iD v))
        exact (prefix_old_in_box C0 D0 Ch Dh iC iD e boxP near).mpr v
    simp only [freshHead,meets,single,lC,lD,true_and,atSnap n kC kD now,atSnap (n-1) (by omega) (by omega) old]
  · exact ⟨fun c=>False.elim (px (actual_head_box C0 kC c)),
           fun d=>False.elim (px (actual_head_box D0 kD d))⟩

theorem equal_prefix_cap {h g last : Nat} {C D : History} (C0 : Shape h C) (D0 : Shape g D)
    (Ch : 2*(last+1)<h) (Dh : 2*(last+1)<g) :
    ∀ n≤last, DynEq (normalRoom h C) (normalRoom g D) n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro upto
    cases n with
    | zero => intro p q; simp
    | succ n =>
      have EqN := IH n (by omega) (by omega)
      have EqOld := IH (n-1) (by omega) (by omega)
      have nCh : n<2*h := by omega
      have nDh : n<2*g := by omega
      have hx := prefix_heads_eq C0 D0 Ch Dh (Nat.le_of_lt nCh) (Nat.le_of_lt nDh) (show n+1≤last+1 by omega) EqN EqOld
      have rawEq (p q : P) : raw (core h) (normalRoom h C) flatJets n p q ↔
          raw (core g) (normalRoom g D) flatJets n p q := by
        simp only [raw,hx]
      have candEq (p q : P) (P : clockBox (last+1) p) (Q : clockBox (last+1) q) :
          candidate (core h) (normalRoom h C) flatJets n p q ↔
          candidate (core g) (normalRoom g D) flatJets n p q := by
        have X := box_cross P Q
        simp only [candidate,rawEq,prefix_old_in_box C0 D0 Ch Dh (Nat.le_of_lt nCh) (Nat.le_of_lt nDh) EqN P Q,
          prefix_old_in_box C0 D0 Ch Dh (Nat.le_of_lt nCh) (Nat.le_of_lt nDh) EqN X.1 X.2]
      have addedEq (p q : P) (P : clockBox (last+1) p) (Q : clockBox (last+1) q) :
          modelAdded (core h) (normalRoom h C) flatJets n p q ↔
          modelAdded (core g) (normalRoom g D) flatJets n p q := by
        have X := box_cross P Q
        simp only [modelAdded,meetsCross,candEq p q P Q,candEq _ _ X.1 X.2,candEq _ _ X.2 X.1]
      intro p q
      by_cases B : clockBox (last+1) p ∧ clockBox (last+1) q
      · have left := (normalized_autonomous_room C0).step n nCh p q
        have right := (normalized_autonomous_room D0).step n nDh p q
        simp only [core_cap (box_core Ch B.1),core_cap (box_core Ch B.2),true_and,
          prefix_old_in_box C0 D0 Ch Dh (Nat.le_of_lt nCh) (Nat.le_of_lt nDh) EqN B.1 B.2,
          addedEq p q B.1 B.2,addedEq q p B.2 B.1] at left
        simp only [core_cap (box_core Dh B.1),core_cap (box_core Dh B.2),true_and] at right
        exact and_congr (left.trans right.symm) (not_congr (prefix_seed_in_box C0 D0 Ch Dh B.1 B.2))
      · constructor
        · intro Dn
          have box := actual_dynamic_box C0 (by omega : n+1≤2*h) Dn.1 Dn.2
          exact False.elim (B ⟨box_mono (by omega) box.1,box_mono (by omega) box.2⟩)
        · intro Dn
          have box := actual_dynamic_box D0 (by omega : n+1≤2*g) Dn.1 Dn.2
          exact False.elim (B ⟨box_mono (by omega) box.1,box_mono (by omega) box.2⟩)

#print axioms Wider70MovingFront.actual_dynamic_box
#print axioms Wider70MovingFront.prefix_heads_eq
#print axioms Wider70MovingFront.equal_prefix_cap
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

theorem span_ledge (k : Nat) (p q : P) :
    infiniteLedge (shiftSpan k p) (shiftSpan k q) ↔ infiniteLedge p q := by
  simp only [infiniteLedge,shiftSpan]
  omega

theorem span_ridge (k n : Nat) : ridge (n+2*k)=ridge n+3*(k:Int) := by
  unfold ridge
  omega

theorem span_static {K L : Int} {k h n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (X : K+1≤(n:Int)) (S : L+2≤ridge n)
    {p q : P} (win : edgeWindow K L n p q) :
    normalRoom h C 0 p q ↔ normalRoom (h+k) D 0 (shiftSpan k p) (shiftSpan k q) := by
  have x2 : K+1≤((n+2*k:Nat):Int) := by omega
  have s2 : L+2≤ridge (n+2*k) := by rw [span_ridge]; omega
  have win2 : edgeWindow K L (n+2*k) (shiftSpan k p) (shiftSpan k q) := (span_edge_window k).mpr win
  have F (unit : UnitMove p q) : flatWalls p q ↔ flatWalls (shiftSpan k p) (shiftSpan k q) := by
    rw [band_walls_are_ledge win unit X S,band_walls_are_ledge win2 ((span_unit k p q).mpr unit) x2 s2,
      span_ledge,span_ledge]
  have c0 := (normalized_autonomous_room A).seed p q
  have d0 := (normalized_autonomous_room B).seed (shiftSpan k p) (shiftSpan k q)
  have a (U : UnitMove p q) : normalRoom h C 0 p q ↔
      normalRoom (h+k) D 0 (shiftSpan k p) (shiftSpan k q) := by
    rw [c0,d0,span_cap,span_cap,span_rim,span_rim,←F U]
  exact ⟨fun aa=>(a (normal_unit A (by omega : 0≤2*h) aa)).mp aa,
         fun bb=>(a ((span_unit k p q).mp (normal_unit B (by omega : 0≤2*(h+k)) bb))).mpr bb⟩

def RightQuiet (K L : Int) (h : Nat) (C : History) : Prop :=
  ∀ p u, pointWindow K L (2*h) p → ¬freshHead (core h) (normalRoom h C) (2*h) p u

def DynAnchor (K L : Int) (k n : Nat) (G : History) : Prop :=
  ∀ p q, edgeWindow K L n p q →
   ((G n p q ∧ ¬G 0 p q) ↔
    (G (n+2*k) (shiftSpan k p) (shiftSpan k q) ∧ ¬G 0 (shiftSpan k p) (shiftSpan k q)))

theorem wide_anchor_transfer {K L : Int} {k h ref n : Nat} {C D R : History}
    (A : Shape h C) (B : Shape (h+k) D) (Ref : Shape ref R)
    (Ch : 2*(n+2*k+1)<h) (Rh : 2*(n+2*k+1)<ref)
    (X : K+1≤(n:Int)) (S : L+2≤ridge n)
    (dyn : DynAnchor K L k n (normalRoom ref R))
    (live : ShiftSpanHeads k K L (core ref) (core ref) (normalRoom ref R) (normalRoom ref R) n) :
    ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n ∧
    ShiftSpanHeads k K L (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) n := by
  have dh : 2*(n+2*k+1)<h+k := by omega
  have EA := equal_prefix_cap A Ref Ch Rh n (by omega)
  have EB := equal_prefix_cap B Ref dh Rh (n+2*k) (by omega)
  refine ⟨?_,?_⟩
  · intro p q win
    have stat := span_static A B X S win
    have dynEq := (EA p q).trans ((dyn p q win).trans (EB _ _).symm)
    constructor
    · intro Aold
      by_cases seed : normalRoom h C 0 p q
      · exact normal_seed_persist B (by omega) (stat.mp seed)
      · exact (dynEq.mp ⟨Aold,seed⟩).1
    · intro Bold
      by_cases seed : normalRoom (h+k) D 0 (shiftSpan k p) (shiftSpan k q)
      · exact normal_seed_persist A (by omega) (stat.mpr seed)
      · exact (dynEq.mpr ⟨Bold,seed⟩).1
  · intro p u win
    have lhs := prefix_heads_eq A Ref Ch Rh (show n≤2*h by omega) (show n≤2*ref by omega)
      (show n+1≤n+2*k+1 by omega) EA (equal_prefix_cap A Ref Ch Rh (n-1) (by omega)) p u
    have rhs := prefix_heads_eq B Ref dh Rh (show n+2*k≤2*(h+k) by omega) (show n+2*k≤2*ref by omega)
      (show n+2*k+1≤n+2*k+1 by omega) EB (equal_prefix_cap B Ref dh Rh (n+2*k-1) (by omega))
      (shiftSpan k p) (shiftSpan k u)
    exact lhs.trans ((live p u win).trans rhs.symm)

theorem wide_terminal_transfer {K L : Int} {k h ref n : Nat} {C D R : History}
    (A : Shape h C) (B : Shape (h+k) D) (Ref : Shape ref R)
    (Ch : 2*(n+2*k+1)<h) (Rh : 2*(n+2*k+1)<ref) (H : 2≤n)
    (X : K+1≤(n:Int)) (S : L+2≤ridge n)
    (dyn : DynAnchor K L k n (normalRoom ref R))
    (live : ShiftSpanHeads k K L (core ref) (core ref) (normalRoom ref R) (normalRoom ref R) n) :
    RightQuiet K L h C ↔ RightQuiet K L (h+k) D := by
  have start := wide_anchor_transfer A B Ref Ch Rh X S dyn live
  have alive := (span_actual_travel_of_heads k A B H start.1 start.2 (2*h-n) (by omega)).2
  have end1 : n+(2*h-n)=2*h := by omega
  rw [end1] at alive
  have end2 : 2*h+2*k=2*(h+k) := by omega
  constructor
  · intro qsmall p u w F
    have w0 : pointWindow K L (2*h) (backSpan k p) := by
      apply (span_point k).mp
      simpa only [span_back,end2] using w
    have E := alive (backSpan k p) (backSpan k u) w0
    exact qsmall (backSpan k p) (backSpan k u) w0
      (E.mpr (by simpa only [span_back,end2] using F))
  · intro qbig p u win F
    have w0 := (span_point k).mpr win
    rw [end2] at w0
    have ff := (alive p u win).mp F
    rw [end2] at ff
    exact qbig (shiftSpan k p) (shiftSpan k u) w0 ff

#print axioms Wider70MovingFront.span_static
#print axioms Wider70MovingFront.wide_anchor_transfer
#print axioms Wider70MovingFront.wide_terminal_transfer
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

theorem natural_period_extension (Q : Nat→Prop) {base period : Nat} (pos : 0<period)
    (initial : ∀ h, base≤h → h<base+period → Q h)
    (next : ∀ h, base≤h → (Q h ↔ Q (h+period))) :
    ∀ h, base≤h → Q h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h inductiveHypothesis =>
    intro good
    by_cases first : h<base+period
    · exact initial h good first
    · have less : h-period<h := by omega
      have prev : base≤h-period := by omega
      have identity : h-period+period=h := by omega
      exact identity ▸ (next (h-period) prev).mp (inductiveHypothesis (h-period) less prev)

theorem right_quiet_wide_from_32_tests (rooms : Nat→History) (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 24 50 32 160 (normalRoom 451 (rooms 451)))
    (periodHeads : ShiftSpanHeads 32 24 50 (core 451) (core 451)
      (normalRoom 451 (rooms 451)) (normalRoom 451 (rooms 451)) 160)
    (baseTests : ∀ h, 451≤h → h<483 → RightQuiet 24 50 h (rooms h)) :
    ∀ h, 451≤h → RightQuiet 24 50 h (rooms h) := by
  apply natural_period_extension (fun h => RightQuiet 24 50 h (rooms h))
    (base:=451) (period:=32) (by decide) baseTests
  intro h width
  exact wide_terminal_transfer (Shapes h) (Shapes (h+32)) (Shapes 451)
    (by omega) (by decide) (by decide) (by decide) (by decide) periodEdges periodHeads

#print axioms Wider70MovingFront.right_quiet_wide_from_32_tests
end Wider70MovingFront

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

theorem depth_window_bridge {h n : Nat} {p : P}
    (lag : (n:Int)-p.1≤24)
    (dep : depth h p=((n/2:Nat):Int) ∨ depth h p=((n/2:Nat):Int)+2) :
    pointWindow 24 50 n (down h p) := by
  simp only [pointWindow,dx,ds,ridge,psum,down,depth] at *
  omega

theorem terminal_window_bridge {h : Nat} {p : P} (C : core h p)
    (lag : (2*(h:Int))-p.1≤24) : pointWindow 24 50 (2*h) p := by
  simp only [pointWindow,dx,ds,ridge,psum,core] at *
  omega

def GuardsIn (I : Nat→P→Prop) (h : Nat) (C : History) : Prop :=
  ∀ n, n<2*h → n%2=0 → ∀ u v p : P,
    lower u → lower p → freshHead everywhere C n u v →
    (depth h u=((n/2:Nat):Int) ∨ depth h u=((n/2:Nat):Int)+2) →
    2*depth h p<(n+1:Nat) → turn v u p → I n u →
    meets C n p ∨ (diag u p ∧ C n (crossA u p) (crossB u p))

theorem exact_guard_split {h : Nat} {C : History} :
    BorderGuards h C ↔
      GuardsIn (fun n u=>pointWindow 24 50 n (down h u)) h C ∧
      GuardsIn (fun n u=>24<(n:Int)-u.1) h C := by
  constructor
  · intro full
    exact ⟨fun n t e u v p a b f d z U _=>full n t e u v p a b f d z U,
           fun n t e u v p a b f d z U _=>full n t e u v p a b f d z U⟩
  · rintro ⟨front,far⟩ n t e u v p a b f d z U
    by_cases lag : (n:Int)-u.1≤24
    · exact front n t e u v p a b f d z U (depth_window_bridge lag d)
    · exact far n t e u v p a b f d z U (by omega)

def trackedOld (K L : Int) (h : Nat) (C : History) (n : Nat) (p q : P) : Prop :=
  normalRoom h C 0 p q ∨ bandOld K L (normalRoom h C) n p q

theorem tracked_old_sound {K L : Int} {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (result : trackedOld K L h C n p q) :
    C n (up h p) (up h q) := by
  rcases result with S|D
  · exact (normal_seed_persist W N S).1
  · exact D.2.1

theorem tracked_blocker_sound {K L : Int} {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {u p : P}
    (data : (∃ q, trackedOld K L h C n p q) ∨
     (diag u p ∧ trackedOld K L h C n (crossA u p) (crossB u p))) :
    meets C n (up h p) ∨ (diag (up h u) (up h p) ∧ C n (crossA (up h u) (up h p)) (crossB (up h u) (up h p))) := by
  rcases data with ⟨q,S⟩|⟨D,O⟩
  · exact Or.inl ⟨up h q,tracked_old_sound W N S⟩
  · refine Or.inr ⟨(diag_up h u p).mpr D,?_⟩
    simpa only [crossA_up,crossB_up] using tracked_old_sound W N O

theorem actual_quiet_from_front_far {h : Nat} {C : History} (W : Shape h C)
    (guardHere : GuardsIn (fun n u=>pointWindow 24 50 n (down h u)) h C)
    (guardFar : GuardsIn (fun n u=>24<(n:Int)-u.1) h C) :
    empty C (2*h) :=
  exact_room_quiet_of_two_border_bands W (exact_guard_split.mpr ⟨guardHere,guardFar⟩)

theorem quiet_band_implies_terminal_lag {h : Nat} {C : History}
    (quiet : RightQuiet 24 50 h C) {p u : P}
    (F : freshHead (core h) (normalRoom h C) (2*h) p u) :
    24<(2*(h:Int))-p.1 := by
  by_cases far : 24<(2*(h:Int))-p.1
  · exact far
  · exact False.elim (quiet p u (terminal_window_bridge F.1 (by omega)) F)

#print axioms Wider70MovingFront.depth_window_bridge
#print axioms Wider70MovingFront.tracked_blocker_sound
#print axioms Wider70MovingFront.actual_quiet_from_front_far
#print axioms Wider70MovingFront.quiet_band_implies_terminal_lag
end Wider70MovingFront
