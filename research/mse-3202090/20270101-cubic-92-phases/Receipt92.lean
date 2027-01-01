import GreedyCombined
namespace IndependentTypedReceipt92
theorem r38 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=38) : p^3≠q^m+(p-q) := GreedyCoarse38.unbounded p q m hp hq op oq qp hm
#print axioms r38
theorem r296 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=296) : p^3≠q^m+(p-q) := GreedyCoarse296.unbounded p q m hp hq op oq qp hm
#print axioms r296
theorem r128 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=128) : p^3≠q^m+(p-q) := GreedyCoarse128.unbounded p q m hp hq op oq qp hm
#print axioms r128
theorem r332 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=332) : p^3≠q^m+(p-q) := GreedyCoarse332.unbounded p q m hp hq op oq qp hm
#print axioms r332
theorem r92 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=92) : p^3≠q^m+(p-q) := GreedyCoarse92.unbounded p q m hp hq op oq qp hm
#print axioms r92
theorem r182 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=182) : p^3≠q^m+(p-q) := GreedyCoarse182.unbounded p q m hp hq op oq qp hm
#print axioms r182
theorem r248 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=248) : p^3≠q^m+(p-q) := GreedyCoarse248.unbounded p q m hp hq op oq qp hm
#print axioms r248
theorem r76 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=76) : p^3≠q^m+(p-q) := GreedyCoarse76.unbounded p q m hp hq op oq qp hm
#print axioms r76
theorem residual (r : CubicCombined92.ExactResidual92) : DeeperExactCubicH1.H1 :=
  CubicCombined92.exactH1_of_only_uncovered r
#print axioms residual
end IndependentTypedReceipt92
