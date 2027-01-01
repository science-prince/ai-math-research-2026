import GreedyEnd38
import GreedyEnd296
import GreedyEnd128
import GreedyEnd332
import GreedyEnd92
import GreedyEnd182
import GreedyEnd248
import GreedyEnd76
import MultiCombined
namespace CubicCombined92
open DeeperExactCubicH1 CubicInitPhaseBlock
def fresh : List Nat := [38, 296, 128, 332, 92, 182, 248, 76]
def finished : List Nat := CubicCombined36.finished360 ++ fresh
def ExactResidual92 : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%2520≠2480 → m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem freshExcludes (p m j : Nat) (hj : j<8557458)
    (h : m%360∈fresh) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z|z|z|z
  · exact GreedyCoarse38.wholeGrid p m j hj z hp
  · exact GreedyCoarse296.wholeGrid p m j hj z hp
  · exact GreedyCoarse128.wholeGrid p m j hj z hp
  · exact GreedyCoarse332.wholeGrid p m j hj z hp
  · exact GreedyCoarse92.wholeGrid p m j hj z hp
  · exact GreedyCoarse182.wholeGrid p m j hj z hp
  · exact GreedyCoarse248.wholeGrid p m j hj z hp
  · exact GreedyCoarse76.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : ExactResidual92) : H1 := by
  apply CubicCombined36.exactH1_of_only_uncovered
  intro j p m lo hi hq hm ht ho
  by_cases hf : m%360∈fresh
  · exact freshExcludes p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm ht (fun h => (List.mem_append.mp h).elim ho hf)

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e≠2480 ∧ e%360∉finished))

theorem exactly748_remaining : missingLabels.length=748 := by decide +kernel
theorem old_fine_disjoint : (2480:Nat)%360∉finished := by decide +kernel
theorem coarse_distinct : finished.Nodup := by decide +kernel

#print axioms freshExcludes
#print axioms exactH1_of_only_uncovered
#print axioms exactly748_remaining
#print axioms old_fine_disjoint
#print axioms coarse_distinct
end CubicCombined92
