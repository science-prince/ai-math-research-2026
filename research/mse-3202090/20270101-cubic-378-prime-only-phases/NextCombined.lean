import NextEnd2
import NextEnd122
import NextEnd242
import NextEnd4
import NextEnd124
import NextEnd244
import NextEnd10
import NextEnd130
import NextEnd250
import NextEnd14
import NextEnd134
import NextEnd254
import NextEnd16
import NextEnd136
import NextEnd256
import NextEnd22
import NextEnd142
import NextEnd262
import NextEnd26
import NextEnd146
import NextEnd266
import NextEnd28
import NextEnd148
import NextEnd268
import PrimeCombined
namespace CubicCombined378
open DeeperExactCubicH1 CubicInitPhaseBlock
def fresh : List Nat := [2, 122, 242, 4, 124, 244, 10, 130, 250, 14, 134, 254, 16, 136, 256, 22, 142, 262, 26, 146, 266, 28, 148, 268]
def finished : List Nat := CubicCombined210.finished ++ fresh
def ExactResidual378 : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem freshExcludes (p m j : Nat) (hj : j<8557458)
    (h : m%360∈fresh) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact NextCoarse2.wholeGrid p m j hj z hp
  · exact NextCoarse122.wholeGrid p m j hj z hp
  · exact NextCoarse242.wholeGrid p m j hj z hp
  · exact NextCoarse4.wholeGrid p m j hj z hp
  · exact NextCoarse124.wholeGrid p m j hj z hp
  · exact NextCoarse244.wholeGrid p m j hj z hp
  · exact NextCoarse10.wholeGrid p m j hj z hp
  · exact NextCoarse130.wholeGrid p m j hj z hp
  · exact NextCoarse250.wholeGrid p m j hj z hp
  · exact NextCoarse14.wholeGrid p m j hj z hp
  · exact NextCoarse134.wholeGrid p m j hj z hp
  · exact NextCoarse254.wholeGrid p m j hj z hp
  · exact NextCoarse16.wholeGrid p m j hj z hp
  · exact NextCoarse136.wholeGrid p m j hj z hp
  · exact NextCoarse256.wholeGrid p m j hj z hp
  · exact NextCoarse22.wholeGrid p m j hj z hp
  · exact NextCoarse142.wholeGrid p m j hj z hp
  · exact NextCoarse262.wholeGrid p m j hj z hp
  · exact NextCoarse26.wholeGrid p m j hj z hp
  · exact NextCoarse146.wholeGrid p m j hj z hp
  · exact NextCoarse266.wholeGrid p m j hj z hp
  · exact NextCoarse28.wholeGrid p m j hj z hp
  · exact NextCoarse148.wholeGrid p m j hj z hp
  · exact NextCoarse268.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : ExactResidual378) : H1 := by
  apply CubicCombined210.exactH1_of_only_uncovered
  intro j p m lo hi hq hm hold
  by_cases hf : m%360∈fresh
  · exact freshExcludes p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm (fun h => (List.mem_append.mp h).elim hold hf)

def new120 : List Nat := [2, 4, 10, 14, 16, 22, 26, 28]
def all120 : List Nat := CubicCombined210.all120 ++ new120

theorem newModulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (big : 14≤m) (res : m%120∈new120) :
    p^3≠q^m+(p-q) := by
  simp only [new120,List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with h|h|h|h|h|h|h|h
  · exact CubicTriple120.lift m 2 _ h
      (fun z => NextCoarse2.unbounded p q m hp hq op oq qp z big)
      (NextCoarse122.unbounded p q m hp hq op oq qp)
      (NextCoarse242.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 4 _ h
      (fun z => NextCoarse4.unbounded p q m hp hq op oq qp z big)
      (NextCoarse124.unbounded p q m hp hq op oq qp)
      (NextCoarse244.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 10 _ h
      (fun z => NextCoarse10.unbounded p q m hp hq op oq qp z big)
      (NextCoarse130.unbounded p q m hp hq op oq qp)
      (NextCoarse250.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 14 _ h
      (NextCoarse14.unbounded p q m hp hq op oq qp)
      (NextCoarse134.unbounded p q m hp hq op oq qp)
      (NextCoarse254.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 16 _ h
      (NextCoarse16.unbounded p q m hp hq op oq qp)
      (NextCoarse136.unbounded p q m hp hq op oq qp)
      (NextCoarse256.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 22 _ h
      (NextCoarse22.unbounded p q m hp hq op oq qp)
      (NextCoarse142.unbounded p q m hp hq op oq qp)
      (NextCoarse262.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 26 _ h
      (NextCoarse26.unbounded p q m hp hq op oq qp)
      (NextCoarse146.unbounded p q m hp hq op oq qp)
      (NextCoarse266.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 28 _ h
      (NextCoarse28.unbounded p q m hp hq op oq qp)
      (NextCoarse148.unbounded p q m hp hq op oq qp)
      (NextCoarse268.unbounded p q m hp hq op oq qp)

theorem modulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (big : 14≤m) (res : m%120∈all120) :
    p^3≠q^m+(p-q) := by
  rcases List.mem_append.mp res with a|a
  · exact CubicCombined210.modulo120 p q m hp hq op oq qp big a
  · exact newModulo120 p q m hp hq op oq qp big a

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e%360∉finished))

theorem exactly462_remaining : missingLabels.length=462 := by decide +kernel
theorem exactly54_coarse : finished.length=54 ∧ finished.Nodup := by decide +kernel
theorem exactly18_groups : all120.length=18 ∧ all120.Nodup := by decide +kernel

#print axioms freshExcludes
#print axioms exactH1_of_only_uncovered
#print axioms newModulo120
#print axioms modulo120
#print axioms exactly462_remaining
#print axioms exactly54_coarse
#print axioms exactly18_groups
end CubicCombined378
