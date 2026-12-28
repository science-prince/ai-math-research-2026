import MovingFrontV7

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70FoldedExact Wider70CappedRail
open Wider70MovingLine Wider70HalfRoom

theorem leading_window_iff {h : Nat} {C : History} (W : Shape h C) (H : 4≤h)
    {p u : P} (F : freshHead (core h) (normalRoom h C) (2*h-7) p u) :
    pointWindow 0 2 (2*h-7) p ↔ ((2*h-7:Nat):Int)≤p.1 := by
  have folded := (fresh_translate h (projected C) (2*h-7) p u).mp F
  have realHead := (exact_fresh_projected W (by omega) (up h p) (up h u) folded.1).mpr folded
  have par := (live_clock_phase W (by omega) (up h p) (up h u) realHead).2
  have inside := F.1
  have half : (2*h-7)/2=h-4 := by omega
  have odd : (2*h-7)%2=1 := by omega
  simp only [half,depth,up] at par
  unfold core at inside
  unfold pointWindow dx ds ridge psum
  simp only [half,odd]
  constructor
  · rintro ⟨X,_⟩
    omega
  · intro X
    have d : p.1-p.2≤(h:Int)-2 := by omega
    exact ⟨by omega,by omega⟩

theorem leading_column_from_small_board (rooms : Nat→History)
    (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 0 2 2 3 (normalRoom 17 (rooms 17)))
    (periodHeads : ShiftSpanHeads 2 0 2 (core 17) (core 17)
      (normalRoom 17 (rooms 17)) (normalRoom 17 (rooms 17)) 3)
    (base : ∀ p u, pointWindow 0 2 29 p →
      ¬freshHead (core 18) (normalRoom 18 (rooms 18)) 29 p u) :
    ∀ h, 18≤h → h%2=0 → ∀ p u, ((2*h-7:Nat):Int)≤p.1 →
      ¬freshHead (core h) (normalRoom h (rooms h)) (2*h-7) p u := by
  let Q (h : Nat) := ∀ p u, pointWindow 0 2 (2*h-7) p →
    ¬freshHead (core h) (normalRoom h (rooms h)) (2*h-7) p u
  have step {h} (large : 18≤h) (initial : Q h) : Q (h+2) := by
    have anchor:=wide_anchor_transfer (Shapes h) (Shapes (h+2)) (Shapes 17)
      (by omega) (by decide) (by decide) (by decide) periodEdges periodHeads
    have clock0 : 3+(2*h-7-3)=2*h-7 := by omega
    have clock1 : 2*h-7+2*2=2*(h+2)-7 := by omega
    have trans:=(span_actual_travel_of_heads 2 (Shapes h) (Shapes (h+2))
      (by decide : 2≤3) anchor.1 anchor.2 (2*h-7-3) (by omega)).2
    rw [clock0] at trans
    intro p u w F
    have oldw : pointWindow 0 2 (2*h-7) (backSpan 2 p) := by
      apply (span_point 2).mp
      simpa only [span_back,clock1] using w
    have oldF := (trans (backSpan 2 p) (backSpan 2 u) oldw).mpr
      (by simpa only [span_back,clock1] using F)
    exact initial _ _ oldw oldF
  have progression (m : Nat) : Q (18+m*2) := by
    induction m with
    | zero => exact base
    | succ m ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact step (by omega) ih
  intro h Min Even p u near hot
  have stepOK : h=18+(h-18)/2*2 := by omega
  have no : Q h := by rw [stepOK];exact progression ((h-18)/2)
  exact no _ _ ((leading_window_iff (Shapes h) (by omega) hot).mpr near) hot

#print axioms leading_window_iff
#print axioms leading_column_from_small_board
end Wider70MovingFront
