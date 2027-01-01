import MidEnd32
import MidEnd152
import MidEnd272
import MidEnd34
import MidEnd154
import MidEnd274
import MidEnd40
import MidEnd160
import MidEnd280
import MidEnd44
import MidEnd164
import MidEnd284
import MidEnd46
import MidEnd166
import MidEnd286
import MidEnd50
import MidEnd170
import MidEnd290
import MidEnd52
import MidEnd172
import MidEnd292
import MidEnd58
import MidEnd178
import MidEnd298
import MidEnd64
import MidEnd184
import MidEnd304
import MidEnd68
import MidEnd188
import MidEnd308
import NextCombined
namespace CubicCombined588
open DeeperExactCubicH1 CubicInitPhaseBlock
def fresh : List Nat := [32, 152, 272, 34, 154, 274, 40, 160, 280, 44, 164, 284, 46, 166, 286, 50, 170, 290, 52, 172, 292, 58, 178, 298, 64, 184, 304, 68, 188, 308]
def finished : List Nat := CubicCombined378.finished ++ fresh
def Residual : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem freshExcludes (p m j : Nat) (hj : j<8557458)
    (h : m%360∈fresh) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact MidCoarse32.wholeGrid p m j hj z hp
  · exact MidCoarse152.wholeGrid p m j hj z hp
  · exact MidCoarse272.wholeGrid p m j hj z hp
  · exact MidCoarse34.wholeGrid p m j hj z hp
  · exact MidCoarse154.wholeGrid p m j hj z hp
  · exact MidCoarse274.wholeGrid p m j hj z hp
  · exact MidCoarse40.wholeGrid p m j hj z hp
  · exact MidCoarse160.wholeGrid p m j hj z hp
  · exact MidCoarse280.wholeGrid p m j hj z hp
  · exact MidCoarse44.wholeGrid p m j hj z hp
  · exact MidCoarse164.wholeGrid p m j hj z hp
  · exact MidCoarse284.wholeGrid p m j hj z hp
  · exact MidCoarse46.wholeGrid p m j hj z hp
  · exact MidCoarse166.wholeGrid p m j hj z hp
  · exact MidCoarse286.wholeGrid p m j hj z hp
  · exact MidCoarse50.wholeGrid p m j hj z hp
  · exact MidCoarse170.wholeGrid p m j hj z hp
  · exact MidCoarse290.wholeGrid p m j hj z hp
  · exact MidCoarse52.wholeGrid p m j hj z hp
  · exact MidCoarse172.wholeGrid p m j hj z hp
  · exact MidCoarse292.wholeGrid p m j hj z hp
  · exact MidCoarse58.wholeGrid p m j hj z hp
  · exact MidCoarse178.wholeGrid p m j hj z hp
  · exact MidCoarse298.wholeGrid p m j hj z hp
  · exact MidCoarse64.wholeGrid p m j hj z hp
  · exact MidCoarse184.wholeGrid p m j hj z hp
  · exact MidCoarse304.wholeGrid p m j hj z hp
  · exact MidCoarse68.wholeGrid p m j hj z hp
  · exact MidCoarse188.wholeGrid p m j hj z hp
  · exact MidCoarse308.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : Residual) : H1 := by
  apply CubicCombined378.exactH1_of_only_uncovered
  intro j p m lo hi hq hm hold
  by_cases hf : m%360∈fresh
  · exact freshExcludes p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm (fun h => (List.mem_append.mp h).elim hold hf)

def new120 : List Nat := [32, 34, 40, 44, 46, 50, 52, 58, 64, 68]
def all120 : List Nat := CubicCombined378.all120 ++ new120

theorem newModulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (res : m%120∈new120) :
    p^3≠q^m+(p-q) := by
  simp only [new120,List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with h|h|h|h|h|h|h|h|h|h
  · exact CubicTriple120.lift m 32 _ h
      (MidCoarse32.unbounded p q m hp hq op oq qp)
      (MidCoarse152.unbounded p q m hp hq op oq qp)
      (MidCoarse272.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 34 _ h
      (MidCoarse34.unbounded p q m hp hq op oq qp)
      (MidCoarse154.unbounded p q m hp hq op oq qp)
      (MidCoarse274.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 40 _ h
      (MidCoarse40.unbounded p q m hp hq op oq qp)
      (MidCoarse160.unbounded p q m hp hq op oq qp)
      (MidCoarse280.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 44 _ h
      (MidCoarse44.unbounded p q m hp hq op oq qp)
      (MidCoarse164.unbounded p q m hp hq op oq qp)
      (MidCoarse284.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 46 _ h
      (MidCoarse46.unbounded p q m hp hq op oq qp)
      (MidCoarse166.unbounded p q m hp hq op oq qp)
      (MidCoarse286.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 50 _ h
      (MidCoarse50.unbounded p q m hp hq op oq qp)
      (MidCoarse170.unbounded p q m hp hq op oq qp)
      (MidCoarse290.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 52 _ h
      (MidCoarse52.unbounded p q m hp hq op oq qp)
      (MidCoarse172.unbounded p q m hp hq op oq qp)
      (MidCoarse292.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 58 _ h
      (MidCoarse58.unbounded p q m hp hq op oq qp)
      (MidCoarse178.unbounded p q m hp hq op oq qp)
      (MidCoarse298.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 64 _ h
      (MidCoarse64.unbounded p q m hp hq op oq qp)
      (MidCoarse184.unbounded p q m hp hq op oq qp)
      (MidCoarse304.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 68 _ h
      (MidCoarse68.unbounded p q m hp hq op oq qp)
      (MidCoarse188.unbounded p q m hp hq op oq qp)
      (MidCoarse308.unbounded p q m hp hq op oq qp)

theorem modulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (big : 14≤m) (res : m%120∈all120) :
    p^3≠q^m+(p-q) := by
  rcases List.mem_append.mp res with a|a
  · exact CubicCombined378.modulo120 p q m hp hq op oq qp big a
  · exact newModulo120 p q m hp hq op oq qp a

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e%360∉finished))

theorem exactRemaining : missingLabels.length=252 := by decide +kernel
theorem exactCoarse : finished.length=84 ∧ finished.Nodup := by decide +kernel
theorem exactGroups : all120.length=28 ∧ all120.Nodup := by decide +kernel

#print axioms freshExcludes
#print axioms exactH1_of_only_uncovered
#print axioms newModulo120
#print axioms modulo120
#print axioms exactRemaining
#print axioms exactCoarse
#print axioms exactGroups
end CubicCombined588
