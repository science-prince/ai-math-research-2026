
namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70CappedRail

def tipOffset (h : Nat) (p : P) : P := (2*(h:Int)-p.1,(h:Int)-p.2)

def TipAtOffset (K L : Int) (h r : Nat) (C : History) (a b : P) : Prop :=
  ∃ p u, tipOffset h p=a ∧ tipOffset h u=b ∧ pointWindow K L (2*h-r) p ∧
    freshHead (core h) (normalRoom h C) (2*h-r) p u

theorem span_offset (h k : Nat) (p : P) :
    tipOffset (h+k) (shiftSpan k p)=tipOffset h p := by
  apply Prod.ext <;> simp only [tipOffset,shiftSpan,Int.natCast_add] <;> omega

theorem wide_tail_packet {K L : Int} {k h ref n r : Nat} {C D R : History}
    (A : Shape h C) (B : Shape (h+k) D) (Ref : Shape ref R)
    (Ch : 2*(n+2*k+1)<h) (Rh : 2*(n+2*k+1)<ref) (H : 2≤n)
    (X : K+1≤(n:Int)) (S : L+2≤ridge n) (rOK : r≤2*h-n)
    (dyn : DynAnchor K L k n (normalRoom ref R))
    (live : ShiftSpanHeads k K L (core ref) (core ref) (normalRoom ref R) (normalRoom ref R) n)
    (a b : P) :
    TipAtOffset K L h r C a b ↔ TipAtOffset K L (h+k) r D a b := by
  have init := wide_anchor_transfer A B Ref Ch Rh X S dyn live
  have matchNow := (span_actual_travel_of_heads k A B H init.1 init.2 (2*h-r-n) (by omega)).2
  have t0 : n+(2*h-r-n)=2*h-r := by omega
  rw [t0] at matchNow
  have t1 : 2*h-r+2*k=2*(h+k)-r := by omega
  constructor
  · rintro ⟨p,u,hp,hu,w,F⟩
    have w' := (span_point k).mpr w
    have F' := (matchNow p u w).mp F
    rw [t1] at w' F'
    exact ⟨shiftSpan k p,shiftSpan k u,(span_offset h k p).trans hp,(span_offset h k u).trans hu,w',F'⟩
  · rintro ⟨p,u,hp,hu,w,F⟩
    have w' : pointWindow K L (2*h-r) (backSpan k p) := by
      apply (span_point k).mp
      simpa only [span_back,t1] using w
    have F' := (matchNow (backSpan k p) (backSpan k u) w').mpr
      (by simpa only [span_back,t1] using F)
    have hp' : tipOffset h (backSpan k p)=a := by
      rw [←span_offset h k,span_back,hp]
    have hu' : tipOffset h (backSpan k u)=b := by
      rw [←span_offset h k,span_back,hu]
    exact ⟨backSpan k p,backSpan k u,hp',hu',w',F'⟩

theorem dyadic_tail_packet_from_width480 (rooms : Nat→History)
    (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 24 50 32 160 (normalRoom 451 (rooms 451)))
    (periodHeads : ShiftSpanHeads 32 24 50 (core 451) (core 451)
      (normalRoom 451 (rooms 451)) (normalRoom 451 (rooms 451)) 160)
    (k r : Nat) (large : 9≤k) (tail : r≤800) (a b : P) :
    TipAtOffset 24 50 480 r (rooms 480) a b ↔
    TipAtOffset 24 50 (2^k) r (rooms (2^k)) a b := by
  have next (h : Nat) (M : 480≤h) :
      TipAtOffset 24 50 h r (rooms h) a b ↔ TipAtOffset 24 50 (h+32) r (rooms (h+32)) a b :=
    wide_tail_packet (Shapes h) (Shapes (h+32)) (Shapes 451)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by omega)
      periodEdges periodHeads a b
  have general := progression_from_one
    (fun h => TipAtOffset 24 50 480 r (rooms 480) a b ↔ TipAtOffset 24 50 h r (rooms h) a b)
    480 32 Iff.rfl (fun h M G => G.trans (next h M))
  obtain ⟨j,K⟩ := dyadic_in_width480_progression k large
  rw [K]
  exact general j

#print axioms span_offset
#print axioms wide_tail_packet
#print axioms dyadic_tail_packet_from_width480
end Wider70MovingFront
