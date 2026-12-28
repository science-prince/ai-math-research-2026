import DyadBootstrapV2

namespace NarrowLastSeven

/-- The exterior alternative needs the side comparison, not room quiet. -/
theorem terminal_outside_independent {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    {h : Nat} (H : 0<h) (B : onlyExtreme N h) (R : occupiedRear N h)
    (side : SideSnapshot N h) {u p q : P} (f : free N (4*h) u p q)
    (out : ¬relativeRoom h p) :
    p=(2*(h:Int),4*(h:Int)) ∨ p=(4*(h:Int),2*(h:Int)) := by
  have before : free N ((4*h-1)+1) u p q := by rwa [show 4*h-1+1=4*h by omega]
  have off := no_even_axis_single F S (by omega) (by omega) before
  by_cases l : inLeftSide (h:Int) p
  · exact .inl (side_terminal_handoff F H side (onlyExtreme_implies_trapped B) f off l)
  · by_cases r : inLeftSide (h:Int) (mirrorPoint p)
    · have m := reflect_valid_free F.flow S (free_parent_ne F (by omega) f) f
      have x := side_terminal_handoff F H side (onlyExtreme_implies_trapped B) m off.symm r
      exact .inr ((mirror_involution p).symm.trans (congrArg mirrorPoint x))
    · have rel : free N (2*h+(2*h-1+1)) u p q := by
        rwa [show 2*h+(2*h-1+1)=4*h by omega]
      have above := all_free_beyond_rear F h (2*h-1) (by omega) B R rel
      exact False.elim (out ⟨above,by unfold inLeftSide at l; omega,by
        unfold inLeftSide mirrorPoint at r
        dsimp only at r
        omega⟩)

/-- An interior physical terminal source yields a directed head of the finite
    room, regardless of whether the room is sterile at that stage. -/
theorem terminal_inside_independent {N : G} {C : G}
    (F : PhaseRows N) (S : reflectInvariant N) (k : Nat)
    (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k)) (E : emptyCapEdges N (2^k))
    (W : NarrowRoomWall.Shape (2^k) C) {p q u : P}
    (P : relativeRoom (2^k) p) (f : free N (4*2^k) u p q) :
    NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere C (2*2^k)
      (NarrowRoomConcrete.drop (2^k) p) (NarrowRoomConcrete.drop (2^k) u) := by
  let h : Nat := 2^k
  have pos : 0<h := Nat.pow_pos (by decide)
  have ff : free N (2*h+2*h) u (shiftPoint h (NarrowRoomConcrete.drop h p))
      (shiftPoint h (NarrowRoomConcrete.drop h q)) := by
    rw [NarrowRoomConcrete.shift_drop,NarrowRoomConcrete.shift_drop,show 2*h+2*h=4*h by omega]
    exact f
  have place : NarrowRoomLocal.I h (NarrowRoomConcrete.drop h p) := by
    simp only [NarrowRoomLocal.I,NarrowObliqueGuard.room,NarrowObliqueGuard.ht,
      NarrowRoomConcrete.drop, relativeRoom,height] at P ⊢
    omega
  have head := NarrowRoomConcrete.scope_opened_fresh F.flow h (2*h) pos place ff
  have drive := NarrowRoomConcrete.real_room_instance F S k B R E W
  have now := (NarrowRoomSimulation.room_induction drive (2*h) (Nat.le_refl _)).1
  have prev (_ : 0<2*h) := (NarrowRoomSimulation.room_induction drive (2*h-1) (by omega)).1
  have endHead := (NarrowRoomSimulation.heads_match_at now prev _ _).mp head
  exact ⟨True.intro,endHead.2⟩

#print axioms terminal_outside_independent
#print axioms terminal_inside_independent
end NarrowLastSeven
