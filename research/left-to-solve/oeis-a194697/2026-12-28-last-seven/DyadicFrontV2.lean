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
