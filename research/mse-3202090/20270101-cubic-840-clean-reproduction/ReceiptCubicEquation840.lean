import LastCombined
import ExactCubicEquationGlue
namespace IndependentCubicEquationReceipt840
open CubicEquationClassBridge

theorem allLegalModulo120 : legal120.all CubicCombined840.all120.contains=true := by decide +kernel

theorem completeCubicEquation (p q m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (big : 14≤m) (cop : Nat.Coprime 3 m) : p^3≠q^m+(p-q) :=
  completeClasses_implies_cubicEquation CubicCombined840.all120 allLegalModulo120
    CubicCombined840.modulo120 p q m hp hq op oq qp big cop

#print axioms allLegalModulo120
#print axioms completeCubicEquation
end IndependentCubicEquationReceipt840
