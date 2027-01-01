import Triple120
import GroupEnd224
import GroupEnd212
import GroupEnd200
import GroupEnd320
import GroupEnd8
import GreedyCombined

namespace CubicCombined126
open DeeperExactCubicH1 CubicInitPhaseBlock

def added : List Nat := [224,212,200,320,8]
def finished : List Nat := CubicCombined92.finished ++ added

def ExactResidual126 : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem addedFullGrid (p m j : Nat) (hj : j<8557458)
    (h : m%360∈added) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [added,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z
  · exact GroupCoarse224.wholeGrid p m j hj z hp
  · exact GroupCoarse212.wholeGrid p m j hj z hp
  · exact GroupCoarse200.wholeGrid p m j hj z hp
  · exact GroupCoarse320.wholeGrid p m j hj z hp
  · exact GroupCoarse8.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : ExactResidual126) : H1 := by
  apply CubicCombined92.exactH1_of_only_uncovered
  intro j p m lo hi hq hm _ hold
  by_cases hf : m%360∈added
  · exact addedFullGrid p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm (fun h => (List.mem_append.mp h).elim hold hf)

theorem modulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (hm : 14≤m)
    (res : m%120=8 ∨ m%120=80 ∨ m%120=92 ∨ m%120=104) :
    p^3≠q^m+(p-q) := by
  rcases res with h|h|h|h
  · exact CubicTriple120.lift m 8 _ h
      (fun a => GroupCoarse8.unbounded p q m hp hq op oq qp a hm)
      (GreedyCoarse128.unbounded p q m hp hq op oq qp)
      (GreedyCoarse248.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 80 _ h
      (MultiCoarse80.unbounded p q m hp hq op oq qp)
      (GroupCoarse200.unbounded p q m hp hq op oq qp)
      (GroupCoarse320.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 92 _ h
      (GreedyCoarse92.unbounded p q m hp hq op oq qp)
      (GroupCoarse212.unbounded p q m hp hq op oq qp)
      (GreedyCoarse332.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 104 _ h
      (CubicPhase104mod360.no_even_cubic_104mod360 p q m hp hq op oq qp)
      (GroupCoarse224.unbounded p q m hp hq op oq qp)
      (MultiCoarse344.unbounded p q m hp hq op oq qp)

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e%360∉finished))

theorem exactly714_remaining : missingLabels.length=714 := by decide +kernel
theorem old_fine_now_covered : (2480:Nat)%360∈finished := by decide +kernel
theorem exactly18_coarse : finished.length=18 ∧ finished.Nodup := by decide +kernel

#print axioms addedFullGrid
#print axioms exactH1_of_only_uncovered
#print axioms modulo120
#print axioms exactly714_remaining
#print axioms old_fine_now_covered
#print axioms exactly18_coarse
end CubicCombined126
