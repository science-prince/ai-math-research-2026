import Init

namespace Cubic645TerminalAlgebra
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem legacy_gap_bridge (K P G : Nat) (gap : 160000*P+2061276*K^2=G) :
    (G:E)=160000*(P:E)+687092*((K:E)*((K*6:Nat):E)*(2:E)⁻¹) := by
  have A : ((160000:Nat):E)=(160000:E) := Semiring.natCast_eq_ofNat 160000
  have B : ((2061276:Nat):E)=(2061276:E) := Semiring.natCast_eq_ofNat 2061276
  have C : ((6:Nat):E)=(6:E) := Semiring.natCast_eq_ofNat 6
  have M := congrArg (fun i : Nat=>(i:E)) gap
  simp only [Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_pow,A,B] at M
  rw [Semiring.natCast_mul,C]
  have d := Field.inv_mul_cancel (by grind only : (2:E)≠0)
  have h : 687092*((K:E)*((K:E)*6)*(2:E)⁻¹)=2061276*(K:E)^2 := by grind only
  rw [h]
  exact M.symm

theorem log_factor_scaled (G P D x R U V Z J : E)
    (h : G*(R*(160000:E)⁻¹) ≤
      ((2*D)*(3:E)⁻¹)*(3*x)+U+V+P*R+Z*J+1) :
    G*R ≤ 160000*(P*R+(U+1)+V+2*D*x+Z*J) := by
  have n := Field.inv_mul_cancel (by grind only : (160000:E)≠0)
  have c := Field.inv_mul_cancel (by grind only : (3:E)≠0)
  have a := OrderedRing.mul_le_mul_of_nonneg_right h (by grind only : (0:E)≤160000)
  have le : G*(R*(160000:E)⁻¹)*160000=G*R := by grind only
  have re : (((2*D)*(3:E)⁻¹)*(3*x)+U+V+P*R+Z*J+1)*160000
      =160000*(P*R+(U+1)+V+2*D*x+Z*J) := by grind only
  rw [le,re] at a
  exact a

theorem terminal_from_exact_budget (Z G P R U V D J : E)
    (z0 : 0<Z) (gap : G=160000*P+687092*Z)
    (lg : G*R≤160000*(P*R+U+V+D+J))
    (rho : 2557<1000*R)
    (fu : 1000000*U<2244*Z) (fv : 1000000*V<4769990*Z)
    (fd : 1000000*D<3597550*Z) (fj : 1000000*J=2606888*Z) : False := by
  rw [gap] at lg
  have b : (687092:E)*Z*R≤160000*(U+V+D+J) := by grind only
  have q := OrderedRing.mul_pos (by grind only : (0:E)<687092) z0
  have l := OrderedRing.mul_lt_mul_of_pos_right rho q
  have n1 : (2557:E)*(687092*Z)=1756894244*Z := by grind only
  have n2 : (1000:E)*R*(687092*Z)=1000*(687092*Z*R) := by grind only
  rw [n1,n2] at l
  have H := OrderedRing.mul_le_mul_of_nonneg_left b (by grind only : (0:E)≤1000)
  have cap : (1000000:E)*(U+V+D+J)<10976672*Z := by grind only
  have U0 := OrderedRing.mul_lt_mul_of_pos_left cap (by grind only : (0:E)<160)
  have Q : (1000:E)*(160000*(U+V+D+J))=160*(1000000*(U+V+D+J)) := by grind only
  rw [Q] at H
  have c : (160:E)*(10976672*Z)=1756267520*Z := by grind only
  rw [c] at U0
  have margin := OrderedRing.mul_lt_mul_of_pos_right (by grind only : (1756267520:E)<1756894244) z0
  exact (Preorder.not_gt_of_lt margin)
    (Preorder.lt_trans (Preorder.lt_of_lt_of_le l H) U0)

#print axioms legacy_gap_bridge
#print axioms log_factor_scaled
#print axioms terminal_from_exact_budget
end Cubic645TerminalAlgebra
