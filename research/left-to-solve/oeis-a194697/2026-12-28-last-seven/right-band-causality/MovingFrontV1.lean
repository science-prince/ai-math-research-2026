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
