import Init

namespace Cubic645BCastFixtures

theorem centered_nat_bound_cast (D K S : Nat)
    (cap : (250:Int)*(D:Int)<247*(6*(K:Int)*(S:Int))) :
    250*D<247*(6*K*S) := by
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul]
  change (250:Int)*(D:Int)<247*(6*(K:Int)*(S:Int))
  exact cap

theorem quantile_nat_abs_cast (a : Int) (K R : Nat)
    (z : (1500:Int)*(a.natAbs:Int)<247*((K:Int)*6)*6*(R:Int)) :
    1500*a.natAbs<247*(K*6)*6*R := by
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul]
  change (1500:Int)*(a.natAbs:Int)<247*((K:Int)*6)*6*(R:Int)
  exact z

structure SignedPermutation (n : Nat) where
  fn : Fin n → Fin n
  inj : Function.Injective fn
  surj : Function.Surjective fn
  sign : Int

def doubledCenter {n : Nat} (L : Nat) (ell w : Fin n → Nat) (p : SignedPermutation n) : Int :=
  ((List.finRange n).map (fun i => (2*(ell i:Int)-(L:Int)+1)*(w (p.fn i):Int))).sum

def rowPhase {K L : Nat} (i : Fin (K*L)) : Nat := i.val%L

def phaseWeighted {I : Type} (phase coord : I→Nat) (xs : List I) : Int :=
  (xs.map (fun i=>(2*(phase i:Int)-5)*(coord i:Int))).sum

def canonicalPhase {n : Nat} (i : Fin n) : Nat := i.val%6

def actual_weighted_first {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).1.val) (List.finRange (k*6))

theorem joint_phase_cast {K R S : Nat}
    (cols : Fin (K*6)→Fin R×Fin S) (p : SignedPermutation (K*6)) :
    doubledCenter 6 (rowPhase (K:=K) (L:=6)) (fun j=>(cols j).1.val) p =
      actual_weighted_first (fun i=>cols (p.fn i)) := by
  have h (d:Int) : 2*d-(6:Int)+1=2*d-5 := by omega
  have c6 : ((6:Nat):Int)=(6:Int) := rfl
  simp only [doubledCenter,actual_weighted_first,phaseWeighted,canonicalPhase,rowPhase,c6,h]

#print axioms centered_nat_bound_cast
#print axioms quantile_nat_abs_cast
#print axioms joint_phase_cast
end Cubic645BCastFixtures
