
namespace CubicGammaCeilingBridge
open Lean.Grind Std CubicGamma750 CubicRealUnit750 CubicUnitGammaBridge CubicRootAndPowerBounds
  CubicDiscreteLogBounds CubicLogFactorial CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude
  CubicConcreteLogAlgebra
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The real positivity, nontriviality, inverse choice, integer norm and
    rational log threshold all use the same ideal-free cubic order unit. -/
theorem m_threshold_from_real_cubic_unit (p q s : Int) (m : Nat) (U V : C) (u t lam : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (realLog realExp : E→E) (hL : LogLaws realLog) (hE : ExpTermLaw realLog realExp)
    (p1 : φ (-u)+y+z=0) (p2 : φ (-u)*y+φ (-u)*z+y*z= -1) (p3 : φ (-u)*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : (-u)*(-u)*(-u)-(-u)+(q:E)=0) (sgn : s=1∨s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣norm q (sub U (scalar s))) (dV : q∣norm q (sub V (scalar s)))
    (hU : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m)
    (p0 : 0<(p:E)) (u1 : 1<u) (m14 : 14≤m) (even : m%2=0)
    (t750 : (750:E)≤t) (eqt : (q:E)=t^3) 
    (endGamma : realExp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹)
    (head : realExp ((m:E)*smallEll realLog (s:E) (-u)-lam)=(evalInt U (-u))^3)
    (ellUpper : smallEll realLog (s:E) (-u)<601*(200:E)⁻¹*t⁻¹)
    (ellLower : -(smallEll realLog (s:E) (-u))<601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤(1000:E)⁻¹) (lamLower : -lam≤(1000:E)⁻¹)
    (lamUpReal : lam≤5*t*(t^m)⁻¹) (lamLowReal : -lam≤5*t*(t^m)⁻¹) :
    13300<m := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have t2 : (2:E)<t := Preorder.lt_of_lt_of_le (by grind only) t750
  have t1 : 1<t := Preorder.lt_trans (by grind only) t2
  have t0 := Preorder.lt_trans one t1
  have u0 := Preorder.lt_trans one u1
  have eu : u^3-u=t^3 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at eqt ⊢
    grind only
  have uU := (cubic_u_window t u t0 u0 eu).2
  have three : (0:E)<3 := by grind only
  have z0 := OrderedRing.mul_pos three t0
  have w1 : 1<(3:E)*t := by grind only
  have w2 : ((3:E)*t)⁻¹<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right z0).mp
    rwa [Field.inv_mul_cancel (Preorder.ne_of_gt z0),Semiring.one_mul]
  have ux : u+1<2*t := by grind only
  have ell := signed_real_smallEll realLog hL t u s sgn t0 u1 ux
  have ut0 := actual_real_unit_positive p q s m U u u1 p0 sgn even rEq hU
  have ut1 := real_unit_nontrivial realLog realExp hL hE m m14 t _ lam _ t1 ell lamUpReal lamLowReal head
  exact cubic_gamma_actual_m_bound q s m U V (-u) t _ lam y z φ hf mag hm realLog realExp hL hE
    p1 p2 p3 pair rEq sgn utu inv dU dV ut0 ut1 head t750 eqt endGamma ellUpper ellLower lamUpper lamLower

#print axioms m_threshold_from_real_cubic_unit
end CubicGammaCeilingBridge
