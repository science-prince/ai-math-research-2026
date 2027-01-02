import LastEnd70
import LastEnd190
import LastEnd310
import LastEnd74
import LastEnd194
import LastEnd314
import LastEnd82
import LastEnd202
import LastEnd322
import LastEnd88
import LastEnd208
import LastEnd328
import LastEnd94
import LastEnd214
import LastEnd334
import LastEnd98
import LastEnd218
import LastEnd338
import LastEnd100
import LastEnd220
import LastEnd340
import LastEnd106
import LastEnd226
import LastEnd346
import LastEnd110
import LastEnd230
import LastEnd350
import LastEnd112
import LastEnd232
import LastEnd352
import LastEnd116
import LastEnd236
import LastEnd356
import LastEnd118
import LastEnd238
import LastEnd358
import MidCombined
namespace CubicCombined840
open DeeperExactCubicH1 CubicInitPhaseBlock
def fresh : List Nat := [70, 190, 310, 74, 194, 314, 82, 202, 322, 88, 208, 328, 94, 214, 334, 98, 218, 338, 100, 220, 340, 106, 226, 346, 110, 230, 350, 112, 232, 352, 116, 236, 356, 118, 238, 358]
def finished : List Nat := CubicCombined588.finished ++ fresh
def Residual : Prop :=
  ∀ j p m : ℕ, 7040≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    m%360∉finished →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem freshExcludes (p m j : Nat) (hj : j<8557458)
    (h : m%360∈fresh) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact LastCoarse70.wholeGrid p m j hj z hp
  · exact LastCoarse190.wholeGrid p m j hj z hp
  · exact LastCoarse310.wholeGrid p m j hj z hp
  · exact LastCoarse74.wholeGrid p m j hj z hp
  · exact LastCoarse194.wholeGrid p m j hj z hp
  · exact LastCoarse314.wholeGrid p m j hj z hp
  · exact LastCoarse82.wholeGrid p m j hj z hp
  · exact LastCoarse202.wholeGrid p m j hj z hp
  · exact LastCoarse322.wholeGrid p m j hj z hp
  · exact LastCoarse88.wholeGrid p m j hj z hp
  · exact LastCoarse208.wholeGrid p m j hj z hp
  · exact LastCoarse328.wholeGrid p m j hj z hp
  · exact LastCoarse94.wholeGrid p m j hj z hp
  · exact LastCoarse214.wholeGrid p m j hj z hp
  · exact LastCoarse334.wholeGrid p m j hj z hp
  · exact LastCoarse98.wholeGrid p m j hj z hp
  · exact LastCoarse218.wholeGrid p m j hj z hp
  · exact LastCoarse338.wholeGrid p m j hj z hp
  · exact LastCoarse100.wholeGrid p m j hj z hp
  · exact LastCoarse220.wholeGrid p m j hj z hp
  · exact LastCoarse340.wholeGrid p m j hj z hp
  · exact LastCoarse106.wholeGrid p m j hj z hp
  · exact LastCoarse226.wholeGrid p m j hj z hp
  · exact LastCoarse346.wholeGrid p m j hj z hp
  · exact LastCoarse110.wholeGrid p m j hj z hp
  · exact LastCoarse230.wholeGrid p m j hj z hp
  · exact LastCoarse350.wholeGrid p m j hj z hp
  · exact LastCoarse112.wholeGrid p m j hj z hp
  · exact LastCoarse232.wholeGrid p m j hj z hp
  · exact LastCoarse352.wholeGrid p m j hj z hp
  · exact LastCoarse116.wholeGrid p m j hj z hp
  · exact LastCoarse236.wholeGrid p m j hj z hp
  · exact LastCoarse356.wholeGrid p m j hj z hp
  · exact LastCoarse118.wholeGrid p m j hj z hp
  · exact LastCoarse238.wholeGrid p m j hj z hp
  · exact LastCoarse358.wholeGrid p m j hj z hp

theorem exactH1_of_only_uncovered (rest : Residual) : H1 := by
  apply CubicCombined588.exactH1_of_only_uncovered
  intro j p m lo hi hq hm hold
  by_cases hf : m%360∈fresh
  · exact freshExcludes p m j hi hf (CubicRemainingH1.prime_noFactors _ hq)
  · exact rest j p m lo hi hq hm (fun h => (List.mem_append.mp h).elim hold hf)

def new120 : List Nat := [70, 74, 82, 88, 94, 98, 100, 106, 110, 112, 116, 118]
def all120 : List Nat := CubicCombined588.all120 ++ new120

theorem newModulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (res : m%120∈new120) :
    p^3≠q^m+(p-q) := by
  simp only [new120,List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with h|h|h|h|h|h|h|h|h|h|h|h
  · exact CubicTriple120.lift m 70 _ h
      (LastCoarse70.unbounded p q m hp hq op oq qp)
      (LastCoarse190.unbounded p q m hp hq op oq qp)
      (LastCoarse310.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 74 _ h
      (LastCoarse74.unbounded p q m hp hq op oq qp)
      (LastCoarse194.unbounded p q m hp hq op oq qp)
      (LastCoarse314.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 82 _ h
      (LastCoarse82.unbounded p q m hp hq op oq qp)
      (LastCoarse202.unbounded p q m hp hq op oq qp)
      (LastCoarse322.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 88 _ h
      (LastCoarse88.unbounded p q m hp hq op oq qp)
      (LastCoarse208.unbounded p q m hp hq op oq qp)
      (LastCoarse328.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 94 _ h
      (LastCoarse94.unbounded p q m hp hq op oq qp)
      (LastCoarse214.unbounded p q m hp hq op oq qp)
      (LastCoarse334.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 98 _ h
      (LastCoarse98.unbounded p q m hp hq op oq qp)
      (LastCoarse218.unbounded p q m hp hq op oq qp)
      (LastCoarse338.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 100 _ h
      (LastCoarse100.unbounded p q m hp hq op oq qp)
      (LastCoarse220.unbounded p q m hp hq op oq qp)
      (LastCoarse340.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 106 _ h
      (LastCoarse106.unbounded p q m hp hq op oq qp)
      (LastCoarse226.unbounded p q m hp hq op oq qp)
      (LastCoarse346.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 110 _ h
      (LastCoarse110.unbounded p q m hp hq op oq qp)
      (LastCoarse230.unbounded p q m hp hq op oq qp)
      (LastCoarse350.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 112 _ h
      (LastCoarse112.unbounded p q m hp hq op oq qp)
      (LastCoarse232.unbounded p q m hp hq op oq qp)
      (LastCoarse352.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 116 _ h
      (LastCoarse116.unbounded p q m hp hq op oq qp)
      (LastCoarse236.unbounded p q m hp hq op oq qp)
      (LastCoarse356.unbounded p q m hp hq op oq qp)
  · exact CubicTriple120.lift m 118 _ h
      (LastCoarse118.unbounded p q m hp hq op oq qp)
      (LastCoarse238.unbounded p q m hp hq op oq qp)
      (LastCoarse358.unbounded p q m hp hq op oq qp)

theorem modulo120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (big : 14≤m) (res : m%120∈all120) :
    p^3≠q^m+(p-q) := by
  rcases List.mem_append.mp res with a|a
  · exact CubicCombined588.modulo120 p q m hp hq op oq qp big a
  · exact newModulo120 p q m hp hq op oq qp a

def missingLabels : List Nat :=
  (List.range 2520).filter (fun e => decide ((e%6=2∨e%6=4) ∧ e%360∉finished))

theorem exactRemaining : missingLabels.length=0 := by decide +kernel
theorem exactCoarse : finished.length=120 ∧ finished.Nodup := by decide +kernel
theorem exactGroups : all120.length=40 ∧ all120.Nodup := by decide +kernel


def legal360 : List Nat := (List.range 360).filter (fun e=>decide (e%6=2∨e%6=4))

theorem allLegalClosed : legal360.all finished.contains=true := by decide +kernel

theorem fullLeaf : H1 := by
  apply exactH1_of_only_uncovered
  intro j p m lo hi hq hm openPhase
  have cell : m%360∈legal360 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    rw [Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact decide_eq_true hm
  exact False.elim (openPhase (List.contains_iff_mem.mp (List.all_eq_true.mp allLegalClosed _ cell)))

#print axioms allLegalClosed
#print axioms fullLeaf

#print axioms freshExcludes
#print axioms exactH1_of_only_uncovered
#print axioms newModulo120
#print axioms modulo120
#print axioms exactRemaining
#print axioms exactCoarse
#print axioms exactGroups
end CubicCombined840
