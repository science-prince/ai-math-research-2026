import PrimeEnd20
import PrimeEnd140
import PrimeEnd86
import PrimeEnd326
import PrimeEnd158
import PrimeEnd278
import PrimeEnd56
import PrimeEnd176
import PrimeEnd62
import PrimeEnd302
import PrimeEnd196
import PrimeEnd316
import GroupCombined
namespace CubicCombined210
open DeeperExactCubicH1 CubicInitPhaseBlock
def fresh : List Nat := [20, 140, 86, 326, 158, 278, 56, 176, 62, 302, 196, 316]
def finished : List Nat := CubicCombined126.finished ++ fresh
def ExactResidual210 : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem freshExcludes (p m j : Nat) (hj : j<8557458)
    (h : m%360∈fresh) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z
  · exact PrimeCoarse20.wholeGrid p m j hj z hp
  · exact PrimeCoarse140.wholeGrid p m j hj z hp
  · exact PrimeCoarse86.wholeGrid p m j hj z hp
  · exact PrimeCoarse326.wholeGrid p m j hj z hp
  · exact PrimeCoarse158.wholeGrid p m j hj z hp
  · exact PrimeCoarse278.wholeGrid p m j hj z hp
  · exact PrimeCoarse56.wholeGrid p m j hj z hp
  · exact PrimeCoarse176.wholeGrid p m j hj z hp
  · exact PrimeCoarse62.wholeGrid p m j hj z hp
  · exact PrimeCoarse302.wholeGrid p m j hj z hp
  · exact PrimeCoarse196.wholeGrid p m j hj z hp
  · exact PrimeCoarse316.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : ExactResidual210) : H1 := by
  apply CubicCombined126.exactH1_of_only_uncovered
  intro j p m lo hi hq hm hold
  by_cases hf : m%360∈fresh
  · exact freshExcludes p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm (fun h => (List.mem_append.mp h).elim hold hf)

def new120 : List Nat := [20,86,38,56,62,76]
def all120 : List Nat := [8,80,92,104] ++ new120

theorem newModulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (res : m%120∈new120) :
    p^3≠q^m+(p-q) := by
  simp only [new120,List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with h|h|h|h|h|h
  · exact CubicTriple120.lift m 20 _ h
      (PrimeCoarse20.unbounded p q m hp hq op oq qp)
      (PrimeCoarse140.unbounded p q m hp hq op oq qp)
      (MultiCoarse260.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 86 _ h
      (PrimeCoarse86.unbounded p q m hp hq op oq qp)
      (MultiCoarse206.unbounded p q m hp hq op oq qp)
      (PrimeCoarse326.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 38 _ h
      (GreedyCoarse38.unbounded p q m hp hq op oq qp)
      (PrimeCoarse158.unbounded p q m hp hq op oq qp)
      (PrimeCoarse278.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 56 _ h
      (PrimeCoarse56.unbounded p q m hp hq op oq qp)
      (PrimeCoarse176.unbounded p q m hp hq op oq qp)
      (GreedyCoarse296.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 62 _ h
      (PrimeCoarse62.unbounded p q m hp hq op oq qp)
      (GreedyCoarse182.unbounded p q m hp hq op oq qp)
      (PrimeCoarse302.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 76 _ h
      (GreedyCoarse76.unbounded p q m hp hq op oq qp)
      (PrimeCoarse196.unbounded p q m hp hq op oq qp)
      (PrimeCoarse316.unbounded p q m hp hq op oq qp)

theorem modulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (big : 14≤m) (res : m%120∈all120) :
    p^3≠q^m+(p-q) := by
  rcases List.mem_append.mp res with a|a
  · have bb : m%120=8 ∨ m%120=80 ∨ m%120=92 ∨ m%120=104 := by simpa using a
    exact CubicCombined126.modulo120 p q m hp hq op oq qp big bb
  · exact newModulo120 p q m hp hq op oq qp a

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e%360∉finished))

theorem exactly630_remaining : missingLabels.length=630 := by decide +kernel
theorem exactly30_coarse : finished.length=30 ∧ finished.Nodup := by decide +kernel
theorem exactly10_groups : all120.length=10 ∧ all120.Nodup := by decide +kernel

#print axioms freshExcludes
#print axioms exactH1_of_only_uncovered
#print axioms newModulo120
#print axioms modulo120
#print axioms exactly630_remaining
#print axioms exactly30_coarse
#print axioms exactly10_groups
end CubicCombined210
