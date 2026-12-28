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
