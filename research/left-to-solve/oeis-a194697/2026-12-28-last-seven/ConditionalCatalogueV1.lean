import ActualSideV4
import RoomFiniteStockV6

namespace Wider70Conditional
open OMA.S_oeis_a194697
open NarrowLastSeven Wider70Stock WiderRoomStock Wider70SideStock

/-- A single terminal-room oracle is now the only remaining exact mathematical
    input to the original A194697 narrow-tip theorem. -/
theorem finish_from_oblique_quiet
    (quiet : ∀ k : Nat, 1 ≤ k → (WiderRoomStock.state (2^k) (2*2^k)).2=∅) :
    OMA.R_oeis_a194697_R1.H1 := by
  have terminal : ∀ k : Nat, 1 ≤ k → ∀ p u,
      ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere (hist (2^k)) (2*2^k) p u := by
    intro k pos p u Hd
    have entry := state_live.mpr Hd
    rw [quiet k pos] at entry
    exact Finset.notMem_empty _ entry
  have closed := final_dyadic_freezes_from_native_inputs actual_phase actual_reflection actual_seed
    (fun k=>stock_side_snapshot ⟨k,rfl⟩) (fun k=>hist (2^k)) (fun k=>has_shape (2^k)) terminal
  intro k
  dsimp only
  intro v u d ac single turn neR neL
  let h : Nat := 2^k
  let t : Nat := 2^(k+1)-1
  let q : Point := (v.1+d.1,v.2+d.2)
  have clock : t+1=2*h := by unfold t h; rw [Nat.pow_succ]; have p : 0 < (2:Nat)^k := Nat.pow_pos (by decide); omega
  have A : active v := by simpa only [active,narrowActive,decide_eq_true_eq] using ac
  have ns : NarrowLastSeven.single actual (2*h) v u := by
    rw [←clock]
    exact (same_single t v u).mpr single
  have dv : (q.1-v.1,q.2-v.2)=d := by rcases d with ⟨x,y⟩; simp [q]
  have T : NarrowLastSeven.turn u v q := (same_turn u v q).mpr (by rwa [DyadicTopTwo.Turn,dv])
  have wall := closed k u v q A ns T neL neR
  change isDiag (mkEdge v q)=true ∧ oppDiag (mkEdge v q)∈DyadicTopTwo.narrowGraph t
  refine ⟨(DyadicTopTwo.edge_diag v q).mpr ⟨wall.1,wall.2.1⟩,?_⟩
  rw [DyadicTopTwo.edge_cross]
  have reached := wall.2.2
  rw [←clock,actual_succ,mk_near] at reached
  exact reached

#print axioms finish_from_oblique_quiet
end Wider70Conditional
