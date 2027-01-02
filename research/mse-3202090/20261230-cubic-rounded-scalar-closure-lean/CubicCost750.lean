
namespace CubicCost750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The n! contribution after division by NK; no unbounded monotonicity
    or Stirling result is assumed beyond the ordinary scalar log laws. -/
theorem log_count_cost (log : E→E) (h : LogLaws log) (K : Nat) (hK : 11100≤K)
    (ep : log (66600:E)<56*(5:E)⁻¹) :
    2*((K*6:Nat):E)*log (((K*6:Nat):E))+2 <
      (((K*6:Nat):E)*(K:E))*21*(10000:E)⁻¹ := by
  let k : E := (K:E)
  let N : E := ((K*6:Nat):E)
  let A : E := N*k
  let Y : E := (11100:E)
  let Z : E := (66600:E)
  change 2*N*log N+2<A*21*(10000:E)⁻¹
  have yk : Y≤k := by
    simpa only [Y,k,Semiring.natCast_eq_ofNat] using OrderedRing.natCast_le_natCast_of_le (R:=E) _ _ hK
  have one := OrderedRing.zero_lt_one (R:=E)
  have y0 : 0<Y := by unfold Y; grind only
  have six : (0:E)<6 := by grind only
  have two : (0:E)<2 := by grind only
  have k0 : 0<k := Preorder.lt_of_lt_of_le y0 yk
  have n : N=6*k := by
    simp only [N,k,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6]
    grind only
  have z : Z=6*Y := by unfold Z Y; grind only
  have N0 : 0<N := by rw [n]; exact OrderedRing.mul_pos six k0
  have Z0 : 0<Z := by rw [z]; exact OrderedRing.mul_pos six y0
  have A0 : 0<A := OrderedRing.mul_pos N0 k0
  have ly := log_ge_one_of_four log h Z (show (4:E)≤Z by unfold Z; grind only)
  have zn : Z≤N := by
    rw [z,n]
    exact OrderedRing.mul_le_mul_of_nonneg_left yk (Preorder.le_of_lt six)
  have p := log_ratio_upper_from_one log h N Z Z0 zn ly
  have inv := Field.mul_inv_cancel (Preorder.ne_of_gt Z0)
  have yinv := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have invEQ : N*Z⁻¹=k*Y⁻¹ := by
    have a : N*Z⁻¹*Z=N := by
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt Z0),Semiring.mul_one]
    have b : k*Y⁻¹*Z=N := by
      rw [z,n]
      calc
        _ = (6*k)*(Y*Y⁻¹) := by grind only
        _ = _ := by rw [yinv,Semiring.mul_one]
    have eq := congrArg (fun w : E=>w*Z⁻¹) (a.trans b.symm)
    rwa [Semiring.mul_assoc _ Z Z⁻¹,Semiring.mul_assoc (k*Y⁻¹) Z Z⁻¹,inv,
      Semiring.mul_one,Semiring.mul_one] at eq
  rw [invEQ] at p
  have kInv0 := OrderedRing.mul_pos k0 (Field.IsOrdered.inv_pos_iff.mpr y0)
  have lp := OrderedRing.mul_lt_mul_of_pos_left ep kInv0
  change k*Y⁻¹*log Z<k*Y⁻¹*(56*(5:E)⁻¹) at lp
  have ll := Preorder.lt_of_le_of_lt p lp
  have punch := OrderedRing.mul_lt_mul_of_pos_left ll (OrderedRing.mul_pos two N0)
  have left : 2*N*log N<A*(2*56*(5:E)⁻¹*Y⁻¹) := by
    change 2*N*log N< (N*k)*(2*56*(5:E)⁻¹*Y⁻¹)
    grind only
  have aBig : (600000000:E)≤A := by
    have t1 := OrderedRing.mul_le_mul_of_nonneg_left yk (Preorder.le_of_lt y0)
    have t2 := OrderedRing.mul_le_mul_of_nonneg_right yk (Preorder.le_of_lt k0)
    have c : (600000000:E)≤6*(Y*Y) := by unfold Y; grind only
    have d := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ t1 t2)
      (Preorder.le_of_lt six)
    dsimp only [A]
    rw [n]
    have e : 6*(k*k)=(6*k)*k := by grind only
    rw [←e]
    exact IsPreorder.le_trans _ _ _ c d
  have slack : (0:E)<300000000 := by grind only
  have plus : (2:E)≤A*(300000000:E)⁻¹ := by
    apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ slack).mpr
    have e : (2:E)*300000000=600000000 := by grind only
    rwa [e]
  have v5 : (0:E)<5 := by grind only
  have v10 : (0:E)<10000 := by grind only
  have i5 := Field.mul_inv_cancel (Preorder.ne_of_gt v5)
  have i10 := Field.mul_inv_cancel (Preorder.ne_of_gt v10)
  have iB := Field.mul_inv_cancel (Preorder.ne_of_gt slack)
  have coeff : (2:E)*56*(5:E)⁻¹*Y⁻¹+(300000000:E)⁻¹<21*(10000:E)⁻¹ := by
    have yI : (11100:E)*(11100:E)⁻¹=1 := yinv
    change (2:E)*56*(5:E)⁻¹*(11100:E)⁻¹+(300000000:E)⁻¹<21*(10000:E)⁻¹
    clear h p lp ll punch left ep ly zn yk aBig plus
    grind only
  have low := OrderedRing.mul_lt_mul_of_pos_left coeff A0
  grind only

#print axioms log_count_cost
end CubicCost750
