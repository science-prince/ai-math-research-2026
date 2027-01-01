import PrimeCombined
namespace IndependentTypedReceipt210
theorem r20 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=20) : p^3≠q^m+(p-q) := PrimeCoarse20.unbounded p q m hp hq op oq qp hm
#print axioms r20
theorem r140 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=140) : p^3≠q^m+(p-q) := PrimeCoarse140.unbounded p q m hp hq op oq qp hm
#print axioms r140
theorem r86 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=86) : p^3≠q^m+(p-q) := PrimeCoarse86.unbounded p q m hp hq op oq qp hm
#print axioms r86
theorem r326 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=326) : p^3≠q^m+(p-q) := PrimeCoarse326.unbounded p q m hp hq op oq qp hm
#print axioms r326
theorem r158 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=158) : p^3≠q^m+(p-q) := PrimeCoarse158.unbounded p q m hp hq op oq qp hm
#print axioms r158
theorem r278 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=278) : p^3≠q^m+(p-q) := PrimeCoarse278.unbounded p q m hp hq op oq qp hm
#print axioms r278
theorem r56 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=56) : p^3≠q^m+(p-q) := PrimeCoarse56.unbounded p q m hp hq op oq qp hm
#print axioms r56
theorem r176 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=176) : p^3≠q^m+(p-q) := PrimeCoarse176.unbounded p q m hp hq op oq qp hm
#print axioms r176
theorem r62 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=62) : p^3≠q^m+(p-q) := PrimeCoarse62.unbounded p q m hp hq op oq qp hm
#print axioms r62
theorem r302 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=302) : p^3≠q^m+(p-q) := PrimeCoarse302.unbounded p q m hp hq op oq qp hm
#print axioms r302
theorem r196 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=196) : p^3≠q^m+(p-q) := PrimeCoarse196.unbounded p q m hp hq op oq qp hm
#print axioms r196
theorem r316 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : m%360=316) : p^3≠q^m+(p-q) := PrimeCoarse316.unbounded p q m hp hq op oq qp hm
#print axioms r316
theorem classes120 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (big : 14≤m) (res : m%120∈CubicCombined210.all120) : p^3≠q^m+(p-q) :=
  CubicCombined210.modulo120 p q m hp hq op oq qp big res
theorem residual (r : CubicCombined210.ExactResidual210) : DeeperExactCubicH1.H1 :=
  CubicCombined210.exactH1_of_only_uncovered r
#print axioms classes120
#print axioms residual
end IndependentTypedReceipt210
