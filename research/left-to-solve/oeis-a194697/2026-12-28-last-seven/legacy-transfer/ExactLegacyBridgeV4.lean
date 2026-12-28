import RoomEndpointGenericV2
import LegacyBridgeV6
import ConditionalCatalogueV1

/- Exact bridge of the A194433 accepted chamber-coordinate recurrence and the
   independently verified A194697 restricted phases. Only the mathematical
   terminal conclusion is extracted; the credited legacy input statements and
   induction hypotheses are unchanged. -/
namespace Wider70ExactLegacy
open OMA.S_oeis_a194697

private theorem plus_edge (p q : Point) :
    OMA.S_oeis_a194433.mkEdge p q=mkEdge p q := by
  change OMA.S_oeis_a194443.mkEdge p q=mkEdge p q
  exact Wider70SideStock.same_edge p q

private theorem plus_opp (e : Edge) :
    OMA.S_oeis_a194433.oppDiag e=oppDiag e :=
  plus_edge _ _

theorem board_port (o : Bool) (h : Nat) (c : Int) (t : Nat) :
    OMA.R_oeis_a194433_R1_H1_R1.widerBoard o h c t =
      Wider70LegacyBridge.legacyBoard o h c t := by
  unfold OMA.R_oeis_a194433_R1_H1_R1.widerBoard Wider70LegacyBridge.legacyBoard
  simp only [plus_edge,plus_opp,
    show OMA.S_oeis_a194433.neighbors = neighbors from rfl,
    show OMA.S_oeis_a194433.branchDirs = branchDirs from rfl,
    show OMA.S_oeis_a194433.isDiag = isDiag from rfl]
  rfl

theorem original_from_legacy_inputs
    (j : OMA.R_oeis_a194433_R1_H1_R1.H1)
    (d : OMA.R_oeis_a194433_R1_H1_R1.H2)
    (s : OMA.R_oeis_a194433_R1_H1_R1.H3)
    (c : OMA.R_oeis_a194433_R1_H1_R1.H4) :
    OMA.R_oeis_a194697_R1.H1 := by
  apply Wider70Conditional.finish_from_oblique_quiet
  intro k r
  rw [←Wider70LegacyBridge.legacy_endpoint_coordinates,←board_port]
  apply OMA.R_oeis_a194433_R1_H1_R1.roomEmptyFromInputs j d s c k
  apply Nat.le_of_dvd (Nat.pow_pos (by decide))
  exact Nat.pow_dvd_pow 2 r

#print axioms board_port
#print axioms original_from_legacy_inputs
end Wider70ExactLegacy
