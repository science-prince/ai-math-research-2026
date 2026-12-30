
namespace CubicGamma750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicRootAndPowerBounds
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The size input from the split cubic unit norm. The scalar \`u\` is
    the common modulus of the two nonreal unit values, while \`v\` is
    their common modulus after subtracting the sign. -/
theorem integral_norm_sandwich (q N : Int) (gamma s u v : E)
    (g1 : 1<gamma) (sgn : s=1∨s= -1) (u0 : 0≤u) (un : gamma*(u*u)=1)
    (vlow : 1-u≤v) (vhigh : v≤1+u)
    (rootNorm : (N:E)=(gamma-s)*(v*v)) (divides : q∣N) :
    (q:E)≤(N:E) ∧ (N:E)<8*gamma := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have g0 := Preorder.lt_trans one g1
  have u1 : u<1 := by
    by_cases h : u<1
    · exact h
    · have ul : 1≤u := by grind only
      have a := OrderedRing.mul_le_mul_of_nonneg_right ul u0
      rw [Semiring.one_mul] at a
      have b := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ ul a) (Preorder.le_of_lt g0)
      rw [un,Semiring.mul_one] at b
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le g1 b))
  have v0 : 0<v := by grind only
  have v2 : v<2 := by grind only
  have n0 : 0<gamma-s := by rcases sgn with a|a <;> rw [a] <;> grind only
  have n2 : gamma-s<2*gamma := by rcases sgn with a|a <;> rw [a] <;> grind only
  have vp := OrderedRing.mul_pos v0 v0
  have dv := OrderedRing.mul_lt_mul_of_pos_left v2 v0
  have d2 := OrderedRing.mul_lt_mul_of_pos_right v2 (show (0:E)<2 by grind only)
  have v4 : v*v<4 := by grind only
  have z0 : (0:E)<(N:E) := by rw [rootNorm]; exact OrderedRing.mul_pos n0 vp
  have N0 : (0:Int)<N := OrderedRing.lt_of_intCast_lt_intCast (R:=E) 0 N
    (by simpa only [Ring.intCast_zero] using z0)
  have d := Int.le_of_dvd N0 divides
  have dlo : (q:E)≤(N:E) := by
    have nn : 0≤N-q := by omega
    have toN := Int.toNat_of_nonneg nn
    have pos : (0:E)≤((N-q).toNat:E) := OrderedRing.natCast_nonneg
    rw [←Ring.intCast_natCast,toN,Ring.intCast_sub] at pos
    grind only
  refine ⟨dlo,?_⟩
  rw [rootNorm]
  have a := OrderedRing.mul_lt_mul_of_pos_right n2 vp
  have b := OrderedRing.mul_lt_mul_of_pos_left v4 (OrderedRing.mul_pos (show (0:E)<2 by grind only) g0)
  grind only

theorem real_log_branches_nonzero (log : E→E) (h : LogLaws log) (t u : E)
    (t0 : 0<t) (u1 : 1<u) (u2 : u+1<2*t) :
    t⁻¹ < 2*log (1+u⁻¹)-log (1-u⁻¹) ∧
      t⁻¹ < -(2*log (1-u⁻¹)-log (1+u⁻¹)) := by
  let r := u⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have u0 := Preorder.lt_trans one u1
  have r0 : 0<r := Field.IsOrdered.inv_pos_iff.mpr u0
  have r1 : r<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right u0).mp
    rw [Field.inv_mul_cancel (Preorder.ne_of_gt u0),Semiring.one_mul]
    exact u1
  have i : r*u=1 := Field.inv_mul_cancel (Preorder.ne_of_gt u0)
  have ir := Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  have a := log_positive_perturbation_lower log h r (Preorder.le_of_lt r0)
  have b := h.sub_one_upper (1-r) (by grind only)
  have bp : log (1-r)≤ -r := by grind only
  have p : 0<1+r := by grind only
  have ap : 0<log (1+r) := Preorder.lt_of_lt_of_le
    (OrderedRing.mul_pos r0 (Field.IsOrdered.inv_pos_iff.mpr p)) a
  have t2 : t⁻¹<2*r*(1+r)⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos p
      (OrderedRing.mul_pos t0 u0))).mp
    have j := Field.inv_mul_cancel (Preorder.ne_of_gt p)
    have lhs : t⁻¹*((1+r)*(t*u))=u+1 := by
      calc
        _ = (t⁻¹*t)*(u+r*u) := by grind only
        _ = _ := by rw [ir,i,Semiring.one_mul]
    have rhs : 2*r*(1+r)⁻¹*((1+r)*(t*u))=2*t := by
      calc
        _ = (2*t)*(r*u)*((1+r)⁻¹*(1+r)) := by grind only
        _ = _ := by rw [i,j,Semiring.mul_one,Semiring.mul_one]
    rwa [lhs,rhs]
  have t3 : t⁻¹<2*r := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos t0 u0)).mp
    have lx : t⁻¹*(t*u)=u := by rw [←Semiring.mul_assoc,ir,Semiring.one_mul]
    have rx : 2*r*(t*u)=2*t := by
      calc
        _ = (2*t)*(r*u) := by grind only
        _ = _ := by rw [i,Semiring.mul_one]
    rw [lx,rx]
    grind only
  change t⁻¹ < 2*log (1+r)-log (1-r) ∧ t⁻¹ < -(2*log (1-r)-log (1+r))
  constructor <;> grind only

theorem m_from_integral_unit_size (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m : Nat) (t q gamma ell lam : E) (t750 : (750:E)≤t) (eqt : q=t^3)
    (g1 : 1<gamma) (normCap : q<8*gamma)
    (endGamma : exp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹)
    (ellUpper : ell<601*(200:E)⁻¹*t⁻¹) (ellLower : -ell<601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤(1000:E)⁻¹) (lamLower : -lam≤(1000:E)⁻¹)
    (eq : 3*log gamma=(m:E)*ell-lam∨3*log gamma=-((m:E)*ell-lam)) :
    13300<m := by
  let c : E := 889*(50:E)⁻¹
  let d : E := 601*(200:E)⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have eight : (0:E)<8 := by grind only
  have p750 : (0:E)<750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le p750 t750
  have gamma0 := Preorder.lt_trans one g1
  have f50 : (0:E)<50 := by grind only
  have f200 : (0:E)<200 := by grind only
  have f1000 : (0:E)<1000 := by grind only
  have i50 := Field.mul_inv_cancel (Preorder.ne_of_gt f50)
  have i200 := Field.mul_inv_cancel (Preorder.ne_of_gt f200)
  have i1000 := Field.mul_inv_cancel (Preorder.ne_of_gt f1000)
  have tcube : (750:E)^3≤t^3 := by
    rcases PartialOrder.le_iff_lt_or_eq.mp t750 with l|r
    · exact Preorder.le_of_lt (cube_increasing 750 t (Preorder.le_of_lt p750) t0 l)
    · rw [r]
      exact IsPreorder.le_refl _
  have mc := OrderedRing.mul_le_mul_of_nonneg_right tcube
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr eight))
  have nq : q*(8:E)⁻¹<gamma := (Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ eight).mpr
    (by simpa only [CommSemiring.mul_comm gamma 8] using normCap)
  have expG : exp c≤gamma :=
    Preorder.le_of_lt (Preorder.lt_trans (Preorder.lt_of_lt_of_le endGamma mc)
      (by simpa only [eqt] using nq))
  have lc := h.monotone _ _ (he.exp_pos c) expG
  rw [he.log_exp] at lc
  have em : 3*log gamma≤(m:E)*(d*t⁻¹)+(1000:E)⁻¹ := by
    have mn : 0≤(m:E) := OrderedRing.natCast_nonneg
    have hi := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellUpper) mn
    have lo := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellLower) mn
    rcases eq with p|p <;> rw [p] <;> grind only
  have start : 3*c-(1000:E)⁻¹≤(m:E)*d*t⁻¹ := by grind only
  have coeff : 0<3*c-(1000:E)⁻¹ := by unfold c; grind only
  have v := OrderedRing.mul_le_mul_of_nonneg_right start (Preorder.le_of_lt t0)
  have it := Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  rw [Semiring.mul_assoc, it, Semiring.mul_one] at v
  have w := OrderedRing.mul_le_mul_of_nonneg_left t750 (Preorder.le_of_lt coeff)
  have exactMargin : (13300:E)*d<(3*c-(1000:E)⁻¹)*750 := by
    unfold c d
    grind only
  have fin := Preorder.lt_of_lt_of_le exactMargin (IsPreorder.le_trans _ _ _ w v)
  have d0 : 0<d := OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr f200)
  have th := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right d0).mp fin
  exact OrderedRing.lt_of_natCast_lt_natCast (R:=E) 13300 m
    (by simpa only [Semiring.natCast_eq_ofNat 13300] using th)

#print axioms integral_norm_sandwich
#print axioms real_log_branches_nonzero
#print axioms m_from_integral_unit_size
end CubicGamma750
