import MultiEnd344
import MultiEnd260
import MultiEnd80
import MultiEnd206
import CombinedResidual

namespace CubicCombined36
open DeeperExactCubicH1 CubicInitPhaseBlock

def finished360 : List Nat := [104,344,260,80,206]

def ExactResidual36 : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%2520≠2480 → m%360∉finished360 →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem covered360 (p m j : Nat) (hj : j<8557458)
    (h : m%360∈finished360) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [finished360,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z
  · exact CubicPhase104mod360.coarse_entire_grid p m j hj z hp
  · exact MultiCoarse344.wholeGrid p m j hj z hp
  · exact MultiCoarse260.wholeGrid p m j hj z hp
  · exact MultiCoarse80.wholeGrid p m j hj z hp
  · exact MultiCoarse206.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : ExactResidual36) : H1 := by
  apply exactH1_of_finite
  intro j p m hj hq hm
  have hp : NoFactors (25+24*j) := CubicRemainingH1.prime_noFactors _ hq
  by_cases hs : j<7040
  · exact CubicContiguous7040.first7040 p m j hs hm hp
  by_cases ha : m%2520=2480
  · exact CubicPhase2480.phase_entire_grid p m j hj ha hp
  by_cases hb : m%360∈finished360
  · exact covered360 p m j hj hb hp
  exact rest j p m (by omega) hj hq hm ha hb

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e≠2480 ∧ e%360∉finished360))

theorem exactly804_remaining : missingLabels.length=804 := by decide +kernel
theorem extra_phase_disjoint : (2480:Nat)%360∉finished360 := by decide +kernel
theorem coarse_classes_distinct : finished360.Nodup := by decide +kernel

#print axioms covered360
#print axioms exactH1_of_only_uncovered
#print axioms exactly804_remaining
#print axioms extra_phase_disjoint
#print axioms coarse_classes_distinct
end CubicCombined36
