
namespace CubicScaledError750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial
open CubicGeometry750 CubicGeometryExponentCost
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def aPlus : E := 3951*(500:E)⁻¹
def margin67 : E := 67*(10:E)⁻¹
def margin152 : E := 38*(25:E)⁻¹

structure ScaleConstants : Prop where
  pos : (0:E)<aPlus
  slack : (margin67:E)*c₀<(c₀-aPlus)*(13300:E)
  x04 : (4:E)<x₀
  ratio : (10:E)<margin152*x₀
  error : (aPlus:E)+3+(2-margin67+margin152)*x₀<0
  sep : (0:E)<margin67-margin152
  negative : (2:E)-margin67+margin152<0
  G : 5*(g:E)*6*7*(2:E)⁻¹<20

theorem exact_scaled_error_constants : ScaleConstants (E:=E) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have p2 : (0:E)<2 := by grind only
  have p10 : (0:E)<10 := by grind only
  have p25 : (0:E)<25 := by grind only
  have p50 : (0:E)<50 := by grind only
  have p500 : (0:E)<500 := by grind only
  have p10000 : (0:E)<10000 := by grind only
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt p2)
  have i10 := Field.mul_inv_cancel (Preorder.ne_of_gt p10)
  have i25 := Field.mul_inv_cancel (Preorder.ne_of_gt p25)
  have i50 := Field.mul_inv_cancel (Preorder.ne_of_gt p50)
  have i500 := Field.mul_inv_cancel (Preorder.ne_of_gt p500)
  have i10000 := Field.mul_inv_cancel (Preorder.ne_of_gt p10000)
  constructor <;> simp only [aPlus,margin67,margin152,c₀,x₀,g] <;> grind only

theorem G_times_five_lt (m K R : Nat) (x : E)
    (x0 : 0<x) (m0 : 0<m) (n0 : 0<K) (r0 : 0<R)
    (slots : ((K*6:Nat):E)<(m:E)*x) (rUp : (R:E)<7*x) :
    let G := (g:E)*((K*6:Nat):E)*6*(R:E)*(2:E)⁻¹
    0<G ∧ 5*G < 20*(m:E)*x*x := by
  dsimp only []
  let M : E := (m:E)
  let N : E := ((K*6:Nat):E)
  let r : E := (R:E)
  let G : E := g*N*6*r*(2:E)⁻¹
  change 0<G ∧ 5*G<20*M*x*x
  have one := OrderedRing.zero_lt_one (R:=E)
  have p2 : (0:E)<2 := by grind only
  have p5 : (0:E)<5 := by grind only
  have p6 : (0:E)<6 := by grind only
  have pq : (0:E)<10000 := by grind only
  have pn : (0:E)<1689 := by grind only
  have M0 : 0<M := by
    simpa only [M,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ m0
  have N0 : 0<N := by
    simpa only [N,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _
      (Nat.mul_pos n0 (by decide : 0<6))
  have R0 : 0<r := by
    simpa only [r,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ r0
  have g0 : 0<(g:E) := OrderedRing.mul_pos pn (Field.IsOrdered.inv_pos_iff.mpr pq)
  have G0 : 0<G := OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos g0 N0) p6) R0)
    (Field.IsOrdered.inv_pos_iff.mpr p2)
  refine ⟨G0,?_⟩
  have a := OrderedRing.mul_lt_mul_of_pos_right slots R0
  have b := OrderedRing.mul_lt_mul_of_pos_left rUp (OrderedRing.mul_pos M0 x0)
  let c : E := 5*g*6*(2:E)⁻¹
  have c0 : 0<c := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos p5 g0) p6)
    (Field.IsOrdered.inv_pos_iff.mpr p2)
  have cc := OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_trans a b) c0
  have cst := exact_scaled_error_constants (E:=E)
  have bb := OrderedRing.mul_lt_mul_of_pos_right cst.G (OrderedRing.mul_pos (OrderedRing.mul_pos M0 x0) x0)
  have tie1 : 5*G = c*(N*r) := by unfold G c; grind only
  have tie2 : c*(M*x*(7*x))=(5*g*6*7*(2:E)⁻¹)*(M*x*x) := by unfold c; grind only
  have tie3 : 20*(M*x*x)=20*M*x*x := by grind only
  rw [tie2] at cc
  rw [tie3] at bb
  rw [tie1]
  exact Preorder.lt_trans cc bb

/-- Uniformly controls the scaled lambda term even when m and x have no
    upper bound. No derivative or pow-real API is used. -/
theorem scaled_error_uniform (log : E→E) (h : LogLaws log) (m K R : Nat) (x t radius c : E)
    (mh : 13300≤m) (k0 : 0<K) (r0 : 0<R) (xh : (x₀:E)<x) (t0 : 0<t)
    (rad0 : 0<radius) (logt : log t=x)
    (ceiling : ((K:E)-1)*c₀<(m:E)*x)
    (slots : ((K*6:Nat):E)<(m:E)*x) (rUp : (R:E)<7*x)
    (eradius : 6*82400*log radius<(aPlus:E))
    (e20 : log (20:E)≤3) (e13300 : log (13300:E)≤10) (ex0 : log (x₀:E)≤2)
    (lc : c≤5*t*(t^m)⁻¹) :
    radius^(82400*(K*6))*(c*((g:E)*((K*6:Nat):E)*6*(R:E)*(2:E)⁻¹))<1 := by
  let M : E := (m:E)
  let k : E := (K:E)
  let N : Nat := K*6
  let G : E := g*(N:E)*6*(R:E)*(2:E)⁻¹
  let P : E := t^m
  let J : Nat := 82400*N
  let Y : E := radius^J
  let C : E := Y*(t*P⁻¹)*(5*G)
  let muM : E := M*(13300:E)⁻¹
  change Y*(c*G)<1
  have cst := exact_scaled_error_constants (E:=E)
  have geom := exact_geometric_constants (E:=E)
  have x0 := Preorder.lt_trans geom.x0_pos xh
  have one := OrderedRing.zero_lt_one (R:=E)
  have p5 : (0:E)<5 := by grind only
  have p20 : (0:E)<20 := by grind only
  have p13300 : (0:E)<13300 := by grind only
  have M0 : 0<M := by
    simpa only [M,Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 m (by omega))
  have K0 : 0<k := by
    simpa only [k,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ k0
  have Mu : (13300:E)≤M := by
    simpa only [M,Semiring.natCast_eq_ofNat] using OrderedRing.natCast_le_natCast_of_le (R:=E) _ _ mh
  have P0 : 0<P := pow_pos_explicit t t0 m
  have Y0 : 0<Y := pow_pos_explicit radius rad0 J
  have Gy := G_times_five_lt m K R x x0 (by omega) k0 r0 slots rUp
  have G0 : 0<G := Gy.1
  have fiveG0 : 0<5*G := OrderedRing.mul_pos p5 G0
  have C0 : 0<C := OrderedRing.mul_pos
    (OrderedRing.mul_pos Y0 (OrderedRing.mul_pos t0 (Field.IsOrdered.inv_pos_iff.mpr P0))) fiveG0
  have v0 := h.monotone _ _ fiveG0 (Preorder.le_of_lt Gy.2)
  have log20M : log (20*M*x*x)=log 20 + log M + 2*log x := by
    rw [h.multiply _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos p20 M0) x0) x0,
      h.multiply _ _ (OrderedRing.mul_pos p20 M0) x0,h.multiply _ _ p20 M0]
    grind only
  change log (5*G)≤log (20*M*x*x) at v0
  rw [log20M] at v0
  have lm0 := log_ge_one_of_four log h 13300 (by grind only)
  have mu1 : 1≤muM := by
    apply (Field.IsOrdered.le_mul_inv_iff_mul_le 1 M p13300).mpr
    rwa [Semiring.one_mul]
  have mu0 := Preorder.lt_of_lt_of_le one mu1
  have nr := log_ratio_upper_from_one log h M 13300 p13300 Mu lm0
  change log M≤muM*log 13300 at nr
  have mm := OrderedRing.mul_le_mul_of_nonneg_left e13300 (Preorder.le_of_lt mu0)
  have rpos : 0<(margin152:E) := by
    unfold margin152
    have p25 : (0:E)<25 := by grind only
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr p25)
  have ra := OrderedRing.mul_lt_mul_of_pos_left xh rpos
  have rr := OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_trans cst.ratio ra) mu0
  have logM : log M<margin152*muM*x := by grind only
  have ab : 2*log (x₀:E)<x₀ := by
    have p := cst.x04
    grind only
  have logx := two_log_upper_from_anchor log h x x₀ (Preorder.lt_trans (show (2:E)<4 by grind only) cst.x04)
    (Preorder.le_of_lt xh) ab
  have Ye : (J:E)*log radius < aPlus*k := by
    have p := OrderedRing.mul_lt_mul_of_pos_right eradius K0
    have lift : (J:E)*log radius=(6*82400*log radius)*k := by
      simp only [J,N,k,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 82400,Semiring.natCast_eq_ofNat 6]
      grind only
    rwa [lift]
  have calcSlack : (aPlus:E)*k-M*x<aPlus-margin67*muM*x := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right geom.c0_pos).mp
    have p := OrderedRing.mul_lt_mul_of_pos_left ceiling cst.pos
    have qq := OrderedRing.mul_lt_mul_of_pos_right cst.slack (OrderedRing.mul_pos mu0 x0)
    have id : muM*13300=M := by
      unfold muM
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt p13300),Semiring.mul_one]
    have id2 : (c₀-aPlus)*(13300:E)*(muM*x) = (c₀-aPlus)*M*x := by
      rw [←id]
      grind only
    rw [id2] at qq
    change aPlus*((k-1)*c₀)<aPlus*(M*x) at p
    grind only
  have logC : log C=(J:E)*log radius+(x-M*x)+log (5*G) := by
    unfold C
    rw [h.multiply _ _ (OrderedRing.mul_pos Y0 (OrderedRing.mul_pos t0 (Field.IsOrdered.inv_pos_iff.mpr P0))) fiveG0,
      h.multiply _ _ Y0 (OrderedRing.mul_pos t0 (Field.IsOrdered.inv_pos_iff.mpr P0)),
      log_quotient log h _ _ t0 P0]
    have a : log Y=(J:E)*log radius := log_pow log h _ rad0 J
    have b : log P=M*x := by
      unfold P M
      rw [log_pow log h _ t0 m,logt]
    rw [a,b,logt]
  have mCoef := OrderedRing.mul_le_mul_of_nonneg_left mu1 (Preorder.le_of_lt cst.sep)
  have xt := OrderedRing.mul_le_mul_of_nonneg_right mCoef (Preorder.le_of_lt x0)
  have endx := OrderedRing.mul_lt_mul_of_neg_left xh cst.negative
  have finale : log C<0 := by
    have v := cst.error
    clear lc slots rUp
    grind only
  have upperC : C<1 := by
    by_cases hp : C<1
    · exact hp
    · have le : 1≤C := by grind only
      have endo := h.monotone _ _ one le
      rw [h.one] at endo
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt endo finale))
  have u := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_right lc (Preorder.le_of_lt G0)) (Preorder.le_of_lt Y0)
  have eq : Y*(5*t*(t^m)⁻¹*G)=C := by
    unfold C P
    grind only
  rw [eq] at u
  exact Preorder.lt_of_le_of_lt u upperC

#print axioms exact_scaled_error_constants
#print axioms G_times_five_lt
#print axioms scaled_error_uniform
end CubicScaledError750
