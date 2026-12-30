
namespace CubicActualAnalyticSizes750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicFiniteMagnitude
  CubicConcreteLogAlgebra CubicSmallLog750 CubicConcreteSizes750
open CubicScaledError750 CubicGeometryExponentCost CubicGeometry750
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem scaled_ell_cost (radius t ell M : E) (hT : (750:E)≤t) (M0 : 0≤M)
    (radiusEq : radius^160000=129*(10:E)⁻¹) (hEll : ell<delta*t⁻¹) :
    radius^160000*(ell*M)≤radEll*M := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have p10 : (0:E)<10 := by grind only
  have p200 : (0:E)<200 := by grind only
  have p750 : (0:E)<750 := by grind only
  have p1500000 : (0:E)<1500000 := by grind only
  have inv10 := Field.mul_inv_cancel (Preorder.ne_of_gt p10)
  have inv200 := Field.mul_inv_cancel (Preorder.ne_of_gt p200)
  have inv750 := Field.mul_inv_cancel (Preorder.ne_of_gt p750)
  have inv1500000 := Field.mul_inv_cancel (Preorder.ne_of_gt p1500000)
  have up := OrderedRing.mul_le_mul_of_nonneg_left (inv_le_inv t 750 p750 hT)
    (Preorder.le_of_lt (exact_small_log_endpoints (E:=E)).delta_pos)
  have e := Preorder.le_of_lt (Preorder.lt_of_lt_of_le hEll up)
  have nz : (0:E)<129*(10:E)⁻¹ :=
    OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr p10)
  have F := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_right e M0) (Preorder.le_of_lt nz)
  have eq : (129:E)*(10:E)⁻¹*(delta*(750:E)⁻¹*M)=radEll*M := by
    unfold delta radEll
    grind only
  rwa [eq,←radiusEq] at F

/-- Per-embedding estimates in the integer-scaled radii used by the exact
    six-phase determinant statement. Here the actual roots, their
    norm-square identities, and the elementary scalar laws are inputs. -/
theorem actual_small_logs_scaled (reLog : E→E) (hl : LogLaws reLog)
    (mag : F→E) (hm : Magnitude mag) (log : F→F) (disk : LogDisc mag log)
    (m K R S : Nat) (mh : 13300≤m) (k0 : 0<K) (r0 : 0<R) (s0 : 0<S)
    (t u p q radius X : E) (ht : (750:E)≤t) (up : 0<u)
    (q1 : 1<q) (pq : q<p) (eqt : q=t^3) (equ : u^3-u=t^3) (eqp : p^3-p=q^m-q)
    (s x pF corr : F) (sign : mag s=1) (rp : mag pF=p)
    (roots : mag x=u ∨ mag x*mag x=u*u-1)
    (correction : mag corr=reLog (p^3*((t^m)^3)⁻¹))
    (xh : (x₀:E)<X) (rad0 : 0<radius) (logt : reLog t=X)
    (ceiling : ((K:E)-1)*c₀<(m:E)*X)
    (slots : ((K*6:Nat):E)<(m:E)*X) (rUp : (R:E)<7*X)
    (eradius : 6*82400*reLog radius<(aPlus:E))
    (e20 : reLog (20:E)≤3) (e13300 : reLog (13300:E)≤10) (ex0 : reLog (x₀:E)≤2)
    (radiusEq : radius^160000=129*(10:E)⁻¹) :
    let N := ((K*6:Nat):E)
    let G1 := (g:E)*N*6*(R:E)*(2:E)⁻¹
    let G2 := (g:E)*N*6*(S:E)*(2:E)⁻¹
    radius^160000*(mag (smallEll log s x)*((m:E)*G1+G2))≤
         radEll*((m:E)*G1+G2) ∧
    radius^(82400*(K*6))*(mag (smallLambda log pF x corr)*G1)<1 := by
  dsimp only []
  have sizes := actual_small_log_sizes reLog hl mag hm log disk m (by omega) t u p q ht up q1 pq eqt equ eqp
    s x pF corr sign rp roots correction
  have one := OrderedRing.zero_lt_one (R:=E)
  have t0 := Preorder.lt_of_lt_of_le (show (0:E)<750 by grind only) ht
  have two : (0:E)<2 := by grind only
  have six : (0:E)<6 := by grind only
  have g0 : (0:E)<g := by
    unfold g
    have b : (0:E)<10000 := by grind only
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr b)
  have gpos (A : Nat) (a0 : 0<A) : 0<(g:E)*((K*6:Nat):E)*6*(A:E)*(2:E)⁻¹ := by
    have aPos : (0:E)<(A:E) := by
      simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ a0
    have Npos : (0:E)<((K*6:Nat):E) := by
      simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _
        (Nat.mul_pos k0 (by decide : 0<6))
    have i := Field.IsOrdered.inv_pos_iff.mpr two
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos g0 Npos) six) aPos) i
  have pm : 0≤(m:E) := OrderedRing.natCast_nonneg
  have val := OrderedAdd.add_le_add
    (OrderedRing.mul_nonneg pm (Preorder.le_of_lt (gpos R r0))) (Preorder.le_of_lt (gpos S s0))
  rw [Semiring.add_zero] at val
  exact ⟨scaled_ell_cost radius t _ _ ht val radiusEq sizes.1,
    scaled_error_uniform reLog hl m K R X t radius _ mh k0 r0 xh t0 rad0 logt ceiling slots rUp eradius
      e20 e13300 ex0 (Preorder.le_of_lt sizes.2)⟩

#print axioms scaled_ell_cost
#print axioms actual_small_logs_scaled
end CubicActualAnalyticSizes750
