import MovingFrontV7

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70CappedRail

theorem progression_from_one (Q : Nat → Prop) (base period : Nat) (initial : Q base)
    (next : ∀ h, base ≤ h → Q h → Q (h+period)) :
    ∀ n, Q (base+n*period) := by
  intro n
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact next _ (by omega) ih

theorem dyadic_in_width480_progression (k : Nat) (large : 9 ≤ k) :
    ∃ n, (2:Nat)^k=480+n*32 := by
  obtain ⟨j, jdef⟩ := Nat.exists_eq_add_of_le (by omega : 5≤k)
  have mult : (2:Nat)^k=32*2^j := by
    rw [jdef,Nat.pow_add]
  have minimum : 512 ≤ (2:Nat)^k :=
    Nat.pow_le_pow_right (by decide : 0<2) large
  refine ⟨2^j-15,?_⟩
  omega

theorem dyadic_right_quiet_from_one_base (rooms : Nat→History)
    (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 24 50 32 160 (normalRoom 451 (rooms 451)))
    (periodHeads : ShiftSpanHeads 32 24 50 (core 451) (core 451)
      (normalRoom 451 (rooms 451)) (normalRoom 451 (rooms 451)) 160)
    (baseTest : RightQuiet 24 50 480 (rooms 480)) :
    ∀ k, 9≤k → RightQuiet 24 50 (2^k) (rooms (2^k)) := by
  have closure := progression_from_one (fun h => RightQuiet 24 50 h (rooms h))
    480 32 baseTest (fun h large =>
      (wide_terminal_transfer (Shapes h) (Shapes (h+32)) (Shapes 451)
        (by omega) (by decide) (by decide) (by decide) (by decide) periodEdges periodHeads).mp)
  intro k hk
  obtain ⟨n, h⟩ := dyadic_in_width480_progression k hk
  rw [h]
  exact closure n

#print axioms progression_from_one
#print axioms dyadic_in_width480_progression
#print axioms dyadic_right_quiet_from_one_base
end Wider70MovingFront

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

namespace Wider70QuietTail
open NarrowRoomSimulation NarrowRoomWall

theorem new_head_after_empty_requires_nozzle {h n : Nat} {C : History} (W : Shape h C)
    (T : n<2*h) (quiet : empty C n) {p u : P}
    (F : freshHead everywhere C (n+1) p u) : jets h n u p := by
  have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using F.2.2.1
  have e := (F.2.2.2 u).mpr rfl
  rcases (W.step n T p u).mp e with old|(forward|backward)
  · exact (notOld ⟨u,old⟩).elim
  · rcases forward.1.1 with ⟨v,live,_⟩|nozzle
    · exact (quiet p v live).elim
    · exact (notOld (jet_source_old W T nozzle)).elim
  · rcases backward.1.1 with ⟨v,live,_⟩|nozzle
    · exact (quiet u v live).elim
    · exact nozzle

theorem quiet_odd_step {h n : Nat} {C : History} (W : Shape h C)
    (T : n<2*h) (odd : n%2=1) (quiet : empty C n) : empty C (n+1) := by
  intro p u F
  rcases new_head_after_empty_requires_nozzle W T quiet F with
    ⟨m,_,_,eq,_,_⟩|⟨m,_,_,eq,_,_⟩ <;> omega

theorem pre_final_nozzle_packet {h : Nat} {C : History} (W : Shape h C)
    (H : 4≤h) (quiet : empty C (2*h-6)) {p u : P}
    (F : freshHead everywhere C (2*h-5) p u) :
      let b : Int := 2*h
      (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6)) := by
  have t : 2*h-6+1=2*h-5 := by omega
  rw [←t] at F
  rcases new_head_after_empty_requires_nozzle W (by omega) quiet F with
    ⟨m,_,_,eq,U,P⟩|⟨m,_,_,eq,U,P⟩
  · rw [U,P]
    left
    refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega
  · have px := congrArg Prod.snd P
    have py := congrArg Prod.fst P
    have ux := congrArg Prod.snd U
    have uy := congrArg Prod.fst U
    simp only [NarrowRoomWall.swap] at px py ux uy
    right
    refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega

theorem quiet_from_last_six {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
    empty C (2*h-6) → empty C (2*h) := by
  intro quiet
  apply nominal_last_five W (by omega) (shape_mirror W)
  exact fun _ _ F => pre_final_nozzle_packet W H quiet F

theorem quiet_from_last_seven {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
    empty C (2*h-7) → empty C (2*h) := by
  intro quiet
  apply quiet_from_last_six W H
  have t : 2*h-7+1=2*h-6 := by omega
  rw [←t]
  exact quiet_odd_step W (by omega) (by omega) quiet

#print axioms new_head_after_empty_requires_nozzle
#print axioms quiet_odd_step
#print axioms pre_final_nozzle_packet
#print axioms quiet_from_last_six
#print axioms quiet_from_last_seven
end Wider70QuietTail

namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70FoldedExact Wider70QuietTail Wider70CappedRail

theorem normalized_empty_iff_actual {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h) :
    (∀ p u, ¬freshHead (core h) (normalRoom h C) n p u) ↔ empty C n := by
  rw [←exact_half_exhaustion_iff W N]
  constructor
  · intro H p u F
    apply H (down h p) (down h u)
    apply (fresh_translate h (projected C) n (down h p) (down h u)).mpr
    simpa only [up_down] using F
  · intro H p u F
    exact H (up h p) (up h u) ((fresh_translate h (projected C) n p u).mp F)

theorem wide_dyadic_quiet_from_one_clock_guard (rooms : Nat → History)
    (Shapes : ∀ h, Shape h (rooms h))
    (periodEdges : DynAnchor 24 50 32 160 (normalRoom 451 (rooms 451)))
    (periodHeads : ShiftSpanHeads 32 24 50 (core 451) (core 451)
      (normalRoom 451 (rooms 451)) (normalRoom 451 (rooms 451)) 160)
    (base : ∀ p u, pointWindow 24 50 (2*480-7) p →
      ¬freshHead (core 480) (normalRoom 480 (rooms 480)) (2*480-7) p u)
    (far : ∀ k, 9≤k → ∀ p u, ¬pointWindow 24 50 (2*2^k-7) p →
      ¬freshHead (core (2^k)) (normalRoom (2^k) (rooms (2^k))) (2*2^k-7) p u) :
    ∀ k, 9≤k → empty (rooms (2^k)) (2*2^k) := by
  intro k K
  have height : 4≤(2:Nat)^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k)
  apply quiet_from_last_seven (Shapes (2^k)) height
  apply (normalized_empty_iff_actual (Shapes (2^k)) (by omega)).mp
  intro p u F
  by_cases W : pointWindow 24 50 (2*2^k-7) p
  · have packet := (dyadic_tail_packet_from_width480 rooms Shapes periodEdges periodHeads k 7 K
          (by decide) (tipOffset (2^k) p) (tipOffset (2^k) u)).mpr
          ⟨p,u,rfl,rfl,W,F⟩
    obtain ⟨p0,u0,_,_,W0,F0⟩ := packet
    exact base p0 u0 W0 F0
  · exact far k K p u W F

#print axioms normalized_empty_iff_actual
#print axioms wide_dyadic_quiet_from_one_clock_guard
end Wider70MovingFront
