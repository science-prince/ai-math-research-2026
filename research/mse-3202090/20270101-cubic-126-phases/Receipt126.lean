import GroupCombined
namespace IndependentTypedReceipt126
theorem four120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : 14≤m)
    (h : m%120=8 ∨ m%120=80 ∨ m%120=92 ∨ m%120=104) : p^3≠q^m+(p-q) :=
  CubicCombined126.modulo120 p q m hp hq op oq qp hm h
theorem r8 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : 14≤m) (h : m%360=8) : p^3≠q^m+(p-q) :=
  GroupCoarse8.unbounded p q m hp hq op oq qp h hm
theorem resp (a : CubicCombined126.ExactResidual126) : DeeperExactCubicH1.H1 :=
  CubicCombined126.exactH1_of_only_uncovered a
#print axioms four120
#print axioms r8
#print axioms resp
end IndependentTypedReceipt126
