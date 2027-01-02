
namespace CubicGeometryExponentCost
open Lean.Grind Std CubicGeometry750
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def g : E := 1689*(10000:E)⁻¹
def radEll : E := 77529*(1500000:E)⁻¹

/-- The archimedean cost at the base endpoint 750, with outward rounded
    bounds for both grid sides. -/
theorem exp_cost_exact :
    g*6*c₀*(rPlus*radEll+sPlus*(4+radEll*(x₀:E)⁻¹))<13*(2:E)⁻¹ := by
  unfold g c₀ rPlus sPlus radEll x₀
  have one := OrderedRing.zero_lt_one (R:=E)
  have p2 : (0:E)<2 := by grind only
  have p50 : (0:E)<50 := by grind only
  have p331 : (0:E)<331 := by grind only
  have p500 : (0:E)<500 := by grind only
  have p10000 : (0:E)<10000 := by grind only
  have p1000000 : (0:E)<1000000 := by grind only
  have p1500000 : (0:E)<1500000 := by grind only
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt p2)
  have i50 := Field.mul_inv_cancel (Preorder.ne_of_gt p50)
  have i331 := Field.mul_inv_cancel (Preorder.ne_of_gt p331)
  have i500 := Field.mul_inv_cancel (Preorder.ne_of_gt p500)
  have i10000 := Field.mul_inv_cancel (Preorder.ne_of_gt p10000)
  have i1000000 := Field.mul_inv_cancel (Preorder.ne_of_gt p1000000)
  have i1500000 := Field.mul_inv_cancel (Preorder.ne_of_gt p1500000)
  have pp := OrderedRing.mul_pos p331 (Field.IsOrdered.inv_pos_iff.mpr p50)
  have aa := Field.mul_inv_cancel (Preorder.ne_of_gt pp)
  have eq : ((331:E)*(50:E)⁻¹)⁻¹=50*(331:E)⁻¹ := by
    calc
      _ = (((331:E)*(50:E)⁻¹)⁻¹)*((331*(50:E)⁻¹)*(50*(331:E)⁻¹)) := by grind only
      _ = _ := by grind only
  rw [eq]
  grind only

/-- Symbolically match the actual denominator width and both Cauchy costs
    to the one normalized 6.5 term. -/
theorem two_part_exp_cost (m K R S D : Nat) (x : E) (hK : 0<K)
    (mh : 0<m) (xh : (x₀:E)<x)
    (Kceil : (m:E)*x≤(K:E)*c₀)
    (rUp : (R:E)<rPlus*x) (sUp : (S:E)<sPlus*(m:E))
    (cap : 10000*D < 1689*(K*6)*6*S) :
    let N := ((K*6:Nat):E)
    let G1 := g*N*6*(R:E)*(2:E)⁻¹
    let G2 := g*N*6*(S:E)*(2:E)⁻¹
    2*(radEll*((m:E)*G1+G2))+4*(D:E)*x < N*(K:E)*13*(2:E)⁻¹ := by
  dsimp only []
  let M : E := (m:E)
  let k : E := (K:E)
  let r : E := (R:E)
  let s : E := (S:E)
  let N : E := ((K*6:Nat):E)
  let P : E := g*N*6
  let G1 : E := P*r*(2:E)⁻¹
  let G2 : E := P*s*(2:E)⁻¹
  change 2*(radEll*(M*G1+G2))+4*(D:E)*x < N*k*13*(2:E)⁻¹
  have c := exact_geometric_constants (E:=E)
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have four : (0:E)<4 := by grind only
  have six : (0:E)<6 := by grind only
  have bt : (0:E)<10000 := by grind only
  have np : (0:E)<1689 := by grind only
  have radNum : (0:E)<77529 := by grind only
  have radDen : (0:E)<1500000 := by grind only
  have g0 : 0<(g:E) := OrderedRing.mul_pos np (Field.IsOrdered.inv_pos_iff.mpr bt)
  have r0 : 0<(radEll:E) := OrderedRing.mul_pos radNum (Field.IsOrdered.inv_pos_iff.mpr radDen)
  have x0 := Preorder.lt_trans c.x0_pos xh
  have M0 : 0<M := by
    simpa only [M,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ mh
  have k0 : 0<k := by
    simpa only [k,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ hK
  have N0 : 0<N := by
    simpa only [N,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _
      (Nat.mul_pos hK (by decide : 0<6))
  have P0 : 0<P := OrderedRing.mul_pos (OrderedRing.mul_pos g0 N0) six
  have co := OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ cap
  simp only [Semiring.natCast_mul,Semiring.natCast_eq_ofNat 10000,Semiring.natCast_eq_ofNat 1689,
    Semiring.natCast_eq_ofNat 6] at co
  have cap' : (D:E)<P*s := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left bt).mp
    have bi := Field.mul_inv_cancel (Preorder.ne_of_gt bt)
    have e : 10000*(P*s)=1689*N*6*s := by
      unfold P g
      grind only
    rw [e]
    have ee : N=k*6 := by simp only [N,k,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6]
    simpa only [ee,k,s] using co
  have tight := OrderedRing.mul_lt_mul_of_pos_right cap' (OrderedRing.mul_pos four x0)
  have mid : P*s*(4*x)=P*4*(s*x) := by grind only
  rw [mid] at tight
  have mR := OrderedRing.mul_lt_mul_of_pos_left rUp M0
  have sX := OrderedRing.mul_lt_mul_of_pos_right sUp x0
  have dR := OrderedRing.mul_lt_mul_of_pos_left mR (OrderedRing.mul_pos P0 r0)
  have dS := OrderedRing.mul_lt_mul_of_pos_left sUp (OrderedRing.mul_pos P0 r0)
  have dC := OrderedRing.mul_lt_mul_of_pos_left sX (OrderedRing.mul_pos P0 four)
  have ib := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have first : 2*(radEll*(M*G1+G2))+4*(D:E)*x <
    P*radEll*(M*(rPlus*x))+P*radEll*(sPlus*M)+P*4*(sPlus*M*x) := by
    have e : 2*(radEll*(M*G1+G2))+4*(D:E)*x =
      P*radEll*(M*r)+P*radEll*s+(D:E)*(4*x) := by unfold G1 G2; grind only
    have t := OrderedAdd.add_lt_add (OrderedAdd.add_lt_add dR dS)
      (Preorder.lt_trans tight dC)
    rw [e]
    exact t
  have ix := Field.mul_inv_cancel (Preorder.ne_of_gt c.x0_pos)
  have a := OrderedRing.mul_lt_mul_of_pos_right xh (Field.IsOrdered.inv_pos_iff.mpr c.x0_pos)
  rw [ix] at a
  have b := OrderedRing.mul_lt_mul_of_pos_left a
    (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos P0 r0) c.sp_pos) M0)
  let C : E := rPlus*radEll+sPlus*(4+radEll*(x₀:E)⁻¹)
  have second : P*radEll*(M*(rPlus*x))+P*radEll*(sPlus*M)+P*4*(sPlus*M*x) < P*C*(M*x) := by
    have b' : P*radEll*(sPlus*M)<P*radEll*sPlus*M*(x*(x₀:E)⁻¹) := by
      have u : (P*radEll*sPlus*M)*1=P*radEll*(sPlus*M) := by grind only
      rwa [u] at b
    unfold C
    grind only
  have c0Plus := OrderedRing.mul_pos c.rp_pos r0
  have xInv := Field.IsOrdered.inv_pos_iff.mpr c.x0_pos
  have rr := OrderedRing.mul_pos r0 xInv
  have xx : 0<(4+radEll*(x₀:E)⁻¹) := by grind only
  have yy := OrderedRing.mul_pos c.sp_pos xx
  have C0 : 0<C := by unfold C; grind only
  have last1 := OrderedRing.mul_le_mul_of_nonneg_left Kceil (Preorder.le_of_lt (OrderedRing.mul_pos P0 C0))
  have lc := exp_cost_exact (E:=E)
  change g*6*c₀*C<13*(2:E)⁻¹ at lc
  have t := OrderedRing.mul_lt_mul_of_pos_left lc (OrderedRing.mul_pos N0 k0)
  have last2 : P*C*(k*c₀)<N*k*13*(2:E)⁻¹ := by
    have z : P*C*(k*c₀)=N*k*(g*6*c₀*C) := by unfold P; grind only
    rw [z]
    simpa only [Semiring.mul_assoc] using t
  exact Preorder.lt_trans (Preorder.lt_of_lt_of_le (Preorder.lt_trans first second) last1) last2

#print axioms exp_cost_exact
#print axioms two_part_exp_cost
end CubicGeometryExponentCost
