import Init

namespace Cubic645GeometryAlgebra
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem second_from_product (m x N R : F)
    (mp : 0<m) (xp : 0<x) (Rp : 0<R)
    (hN : N<m*x) (hR : R<7*x) :
    1235*N*R<10000*m*x^2 := by
  have mx0 := OrderedRing.mul_pos mp xp
  have P := Preorder.lt_trans
    (OrderedRing.mul_lt_mul_of_pos_right hN Rp) (OrderedRing.mul_lt_mul_of_pos_left hR mx0)
  have Q := OrderedRing.mul_lt_mul_of_pos_left P (by grind only : (0:F)<1235)
  have X := OrderedRing.mul_pos mp (OrderedRing.sq_pos (Preorder.ne_of_gt xp))
  have J := OrderedRing.mul_lt_mul_of_pos_right (by grind only : (8645:F)<10000) X
  have l : (1235:F)*(N*R)=1235*N*R := by grind only
  have r : (1235:F)*(m*x*(7*x))=8645*(m*x^2) := by grind only
  have j : (10000:F)*(m*x^2)=10000*m*x^2 := by grind only
  rw [l,r] at Q
  rw [j] at J
  exact Preorder.lt_trans Q J

theorem denominator_from_debt (D K N S x P Q : F)
    (xp : 0<x) (kp : 0<K) (np : 0<N)
    (a : 250*D<247*N*S) (b : S*x≤P*(Q*K))
    (cap : 4000000*247*P*Q<3597550*250) :
    2000000*(2*D*x)<3597550*(K*N) := by
  have qN : 0≤(247:F)*N :=
    OrderedRing.mul_nonneg (by grind only) (Preorder.le_of_lt np)
  have A := OrderedRing.mul_lt_mul_of_pos_right a xp
  have B := OrderedRing.mul_le_mul_of_nonneg_left b qN
  have e1 : (247:F)*N*S*x=(247*N)*(S*x) := by grind only
  have e2 : (247:F)*N*(P*(Q*K))=(247*P*Q)*(K*N) := by grind only
  rw [e1] at A
  rw [e2] at B
  have H := OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_of_lt_of_le A B)
    (by grind only : (0:F)<4000000)
  have Qc := OrderedRing.mul_lt_mul_of_pos_right cap (OrderedRing.mul_pos kp np)
  have C : (4000000:F)*((247*P*Q)*(K*N))=(4000000*247*P*Q)*(K*N) := by grind only
  have Z : (4000000:F)*(250*D*x)=(2000000*(2*D*x))*250 := by grind only
  have T : (3597550*250:F)*(K*N)=(3597550*(K*N))*250 := by grind only
  rw [C,Z] at H
  rw [T] at Qc
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (by grind only : (0:F)<250)).mp
    (Preorder.lt_trans H Qc)

theorem triple_norm_sandwich (r q C x y z : F)
    (r0 : 0≤r) (q0 : 0≤q) (C0 : 0≤C) (_x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z)
    (lower : 1≤q*(x*y*z)) (hx : r*x≤C) (hy : r*y≤C) (hz : r*z≤C) :
    r^3≤q*C^3 := by
  have r2 : 0≤r^2 := OrderedRing.sq_nonneg
  have r3 : 0≤r^3 := by rw [show 3=2+1 by rfl,Semiring.pow_succ]; exact OrderedRing.mul_nonneg r2 r0
  have L := OrderedRing.mul_le_mul_of_nonneg_left lower r3
  have eL : r^3*(q*(x*y*z))=q*((r*x)*(r*y)*(r*z)) := by grind only
  rw [Semiring.mul_one,eL] at L
  have xy := IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_right hx (OrderedRing.mul_nonneg r0 y0))
    (OrderedRing.mul_le_mul_of_nonneg_left hy C0)
  have xyz := IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_right xy (OrderedRing.mul_nonneg r0 z0))
    (OrderedRing.mul_le_mul_of_nonneg_left hz (OrderedRing.mul_nonneg C0 C0))
  have eC : C*C*C=C^3 := by grind only
  rw [eC] at xyz
  exact IsPreorder.le_trans _ _ _ L (OrderedRing.mul_le_mul_of_nonneg_left xyz q0)

#print axioms second_from_product
#print axioms denominator_from_debt
#print axioms triple_norm_sandwich
end Cubic645GeometryAlgebra
