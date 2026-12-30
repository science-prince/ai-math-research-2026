
namespace CubicConcreteSizes750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicRootAndPowerBounds
  CubicFiniteMagnitude CubicSmallLog750 CubicConcreteLogAlgebra
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem root_upper_ratio (t u : E) (ht : (750:E)≤t) (hh : u<t+(3*t)⁻¹) : u<(c2:E)*t := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have three : (0:E)<3 := by grind only
  have d : (0:E)<1000000 := by grind only
  have q0 : (0:E)<750 := by grind only
  have it := Field.mul_inv_cancel (Preorder.ne_of_gt d)
  have t0 := Preorder.lt_of_lt_of_le q0 ht
  have p := OrderedRing.mul_pos three t0
  have i := Field.inv_mul_cancel (Preorder.ne_of_gt p)
  have qt := OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt q0)
  have tt := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt t0)
  have l := OrderedRing.mul_lt_mul_of_pos_right hh p
  have a : (t+(3*t)⁻¹)*(3*t)=t*(3*t)+1 := by grind only
  rw [a] at l
  have m : (t:E)*(3*t)+1<c2*t*(3*t) := by
    have min : (750:E)*750≤t*t := by
      have mid : (750:E)*750≤t*750 := qt
      have mid' : t*750≤t*t := tt
      exact IsPreorder.le_trans _ _ _ mid mid'
    have pos : (0:E)<3*(1000000:E)⁻¹ := OrderedRing.mul_pos three (Field.IsOrdered.inv_pos_iff.mpr d)
    have h := OrderedRing.mul_le_mul_of_nonneg_left min (Preorder.le_of_lt pos)
    unfold c2
    grind only
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp (Preorder.lt_trans l m)

theorem inverse_lower_root_ratio (t v : E) (ht : (750:E)≤t) (hv : t-t⁻¹<v) :
    v⁻¹<(c1:E)*t⁻¹ := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have d : (0:E)<500000 := by grind only
  have d750 : (0:E)<750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le d750 ht
  have t1 : 1<t := Preorder.lt_of_lt_of_le (by grind only) ht
  have ti := Field.mul_inv_cancel (Preorder.ne_of_gt t0)
  have rt := Field.IsOrdered.inv_pos_iff.mpr t0
  have r750 := Field.IsOrdered.inv_pos_iff.mpr d750
  have i500 := Field.mul_inv_cancel (Preorder.ne_of_gt d)
  have i750 := Field.mul_inv_cancel (Preorder.ne_of_gt d750)
  have a := inv_le_inv t 750 d750 ht
  have b := OrderedRing.mul_le_mul_of_nonneg_right a (Preorder.le_of_lt rt)
  have c := OrderedRing.mul_le_mul_of_nonneg_left a (Preorder.le_of_lt r750)
  have aq := IsPreorder.le_trans _ _ _ b c
  have small : (750:E)⁻¹<1 := by grind only
  have v0 : 0<v := by grind only
  have pc := (exact_small_log_endpoints (E:=E)).c1_pos
  have eInv : (1:E)<c1*(1-(750:E)⁻¹*(750:E)⁻¹) := by unfold c1; grind only
  have le : (c1:E)*(1-(750:E)⁻¹*(750:E)⁻¹)≤c1*(1-t⁻¹*t⁻¹) :=
    OrderedRing.mul_le_mul_of_nonneg_left (by grind only : 1-(750:E)⁻¹*(750:E)⁻¹≤1-t⁻¹*t⁻¹)
      (Preorder.le_of_lt pc)
  have w := OrderedRing.mul_lt_mul_of_pos_left hv (OrderedRing.mul_pos pc rt)
  have z : c1*(1-t⁻¹*t⁻¹)=c1*t⁻¹*(t-t⁻¹) := by grind only
  rw [←z] at w
  have H := Preorder.lt_trans (Preorder.lt_of_lt_of_le eInv le) w
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right v0).mp
  rwa [Field.inv_mul_cancel (Preorder.ne_of_gt v0)]

theorem one_le_power (t : E) (t1 : 1≤t) (n : Nat) : 1≤t^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,IsPreorder.le_refl]
  | succ n ih =>
    have one := OrderedRing.zero_lt_one (R:=E)
    have p := OrderedRing.mul_le_mul_of_nonneg_right ih
      (Preorder.le_of_lt (Preorder.lt_of_lt_of_le one t1))
    rw [Semiring.one_mul] at p
    rw [Semiring.pow_succ]
    exact IsPreorder.le_trans _ _ _ t1 p

/-- Applies both actual small-log expressions at a single embedding.
    The norm-square identity is the only conjugation/real-root input
    beyond the cubic equation and the scalar complex-log disk rule. -/
theorem actual_small_log_sizes (reLog : E→E) (hl : LogLaws reLog)
    (mag : F→E) (hm : Magnitude mag) (log : F→F) (disk : LogDisc mag log)
    (m : Nat) (mh : 2≤m) (t u p q : E) (ht : (750:E)≤t) (up : 0<u)
    (q1 : 1<q) (pq : q<p) (eqt : q=t^3) (equ : u^3-u=t^3)
    (eqp : p^3-p=q^m-q) (s x pF c : F) (sign : mag s=1)
    (rp : mag pF=p) (roots : mag x=u ∨ mag x*mag x=u*u-1)
    (correction : mag c=reLog (p^3*((t^m)^3)⁻¹)) :
    mag (smallEll log s x)<delta*t⁻¹ ∧
    mag (smallLambda log pF x c)<5*t*(t^m)⁻¹ := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have d : (0:E)<750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le d ht
  have t1 : 1<t := Preorder.lt_of_lt_of_le (by grind only) ht
  have ⟨tl,uh⟩ := cubic_u_window t u t0 up equ
  have ⟨pL,pU⟩ := cubic_p_window p q t m t0 q1 pq eqt eqp
  have ⟨mgL,mgU⟩ := root_modulus_window t u (mag x) t1 tl (hm.nonnegative _) roots
  have hE := ell_modulus_750 mag hm log disk t ht s x sign (inverse_lower_root_ratio _ _ ht mgL)
  have hU := Preorder.lt_of_le_of_lt mgU (root_upper_ratio t u ht uh)
  have pow0 := pow_pos_explicit t t0 m
  have two750 : (2:E)<750 := by grind only
  have sq : (750:E)*t≤t^2 := by
    have v := OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt t0)
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using v
  have too : t^2≤t^m := by
    have eqe : m=2+(m-2) := by omega
    have b := OrderedRing.mul_le_mul_of_nonneg_left (one_le_power t (Preorder.le_of_lt t1) (m-2))
      (Preorder.le_of_lt (pow_pos_explicit t t0 2))
    rw [Semiring.mul_one,←Semiring.pow_add,←eqe] at b
    exact b
  have big := IsPreorder.le_trans _ _ _ sq too
  have th := OrderedRing.mul_lt_mul_of_pos_left t1 d
  have pow1 : 1<t^m := by
    rw [Semiring.mul_one] at th
    exact Preorder.lt_of_lt_of_le (Preorder.lt_trans (by grind only) th) big
  have tpow2 : (2:E)<t*t^m := by
    have e := OrderedRing.mul_lt_mul_of_pos_left pow1 t0
    rw [Semiring.mul_one] at e
    exact Preorder.lt_trans (Preorder.lt_of_lt_of_le two750 ht) e
  have q0 := Preorder.lt_trans one q1
  have raw := eqp
  rw [eqt,cube_pow,←eqt] at raw
  have cr := (real_correction_bound reLog hl p q t m t1 pL pU pow1 tpow2 q0 pq raw).2
  rw [←correction] at cr
  have pM : t^m<mag pF := by rwa [rp]
  exact ⟨hE,lambda_modulus_750 mag hm log disk t (t^m) t0 pow0 big pF x c pM hU cr⟩

#print axioms root_upper_ratio
#print axioms inverse_lower_root_ratio
#print axioms one_le_power
#print axioms actual_small_log_sizes
end CubicConcreteSizes750
