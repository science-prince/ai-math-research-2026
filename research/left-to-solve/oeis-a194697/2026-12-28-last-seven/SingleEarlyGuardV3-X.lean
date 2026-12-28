
namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70FoldedExact Wider70QuietTail Wider70CappedRail
open Wider70MovingLine Wider70HalfRoom

theorem early_cut_window_exact_horizontal {h : Nat} {C : History} (W : Shape h C) (H : 4≤h)
    {p u : P} (F : freshHead (core h) (normalRoom h C) (2*h-7) p u) :
    pointWindow 24 50 (2*h-7) p ↔ (2*h-7:Nat) - (p.1:Int) ≤ 24 := by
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
  · exact And.left
  · intro x
    have d : p.1-p.2≤(h:Int)-2 := by omega
    exact ⟨x,by omega⟩

theorem early_cut_far_x_bound {h : Nat} {C : History} (W : Shape h C) (H : 4≤h)
    {p u : P} (F : freshHead (core h) (normalRoom h C) (2*h-7) p u) :
    ¬pointWindow 24 50 (2*h-7) p ↔ p.1≤2*(h:Int)-32 := by
  rw [early_cut_window_exact_horizontal W H F]
  omega

theorem wide_dyadic_quiet_from_only_far_x (rooms : Nat → History)
    (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 24 50 32 160 (normalRoom 451 (rooms 451)))
    (periodHeads : ShiftSpanHeads 32 24 50 (core 451) (core 451)
      (normalRoom 451 (rooms 451)) (normalRoom 451 (rooms 451)) 160)
    (base : ∀ p u, pointWindow 24 50 (2*480-7) p →
      ¬freshHead (core 480) (normalRoom 480 (rooms 480)) (2*480-7) p u)
    (far : ∀ k, 9≤k → ∀ p u, p.1≤2*((2^k:Nat):Int)-32 →
      ¬freshHead (core (2^k)) (normalRoom (2^k) (rooms (2^k))) (2*2^k-7) p u) :
    ∀ k, 9≤k → empty (rooms (2^k)) (2*2^k) := by
  apply wide_dyadic_quiet_from_one_clock_guard rooms Shapes periodEdges periodHeads base
  intro k K p u outside F
  have lower : 4≤(2:Nat)^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k)
  exact far k K p u ((early_cut_far_x_bound (Shapes (2^k)) lower F).mp outside) F

#print axioms early_cut_window_exact_horizontal
#print axioms early_cut_far_x_bound
#print axioms wide_dyadic_quiet_from_only_far_x
end Wider70MovingFront
