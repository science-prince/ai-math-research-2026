import WideJoined7040
import CoarseUnbounded
import WholeUnbounded
import RemainingH1

namespace CubicCombinedResidual
open DeeperExactCubicH1 CubicInitPhaseBlock

def ExactResidual : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%2520≠2480 → m%360≠104 →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem exactH1_of_only_uncovered (rest : ExactResidual) : H1 := by
  apply exactH1_of_finite
  intro j p m hj hq hm
  have hp : NoFactors (25+24*j) := CubicRemainingH1.prime_noFactors _ hq
  by_cases hs : j<7040
  · exact CubicContiguous7040.first7040 p m j hs hm hp
  by_cases ha : m%2520=2480
  · exact CubicPhase2480.phase_entire_grid p m j hj ha hp
  by_cases hb : m%360=104
  · exact CubicPhase104mod360.coarse_entire_grid p m j hj hb hp
  exact rest j p m (by omega) hj hq hm ha hb

def missingPhases : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e≠2480 ∧ e%360≠104))

theorem exactly832_missing : missingPhases.length=832 := by decide +kernel
theorem disjoint_completed : (2480:Nat)%360≠104 := by decide +kernel
theorem exact_remaining_grid : (8557458:Nat)-7040=8550418 := by decide +kernel

#print axioms exactH1_of_only_uncovered
#print axioms exactly832_missing
#print axioms disjoint_completed
#print axioms exact_remaining_grid
end CubicCombinedResidual

