import MultiCombined

namespace IndependentTypedReceipt36
theorem r344 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=344) : p^3≠q^m+(p-q) := MultiCoarse344.unbounded p q m hp hq op oq qp hm
theorem r260 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=260) : p^3≠q^m+(p-q) := MultiCoarse260.unbounded p q m hp hq op oq qp hm
theorem r80 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=80) : p^3≠q^m+(p-q) := MultiCoarse80.unbounded p q m hp hq op oq qp hm
theorem r206 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=206) : p^3≠q^m+(p-q) := MultiCoarse206.unbounded p q m hp hq op oq qp hm

theorem residual (r : CubicCombined36.ExactResidual36) : DeeperExactCubicH1.H1 :=
  CubicCombined36.exactH1_of_only_uncovered r
#print axioms r344
#print axioms r260
#print axioms r80
#print axioms r206
#print axioms residual
end IndependentTypedReceipt36
