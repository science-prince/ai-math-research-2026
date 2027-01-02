
namespace CubicCardano750
open Lean.Grind Std CubicLogFactorial CubicRootAndPowerBounds
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- Only elementary positive real radicals are needed, not an IVT
    or an algebraic-number-field construction. -/
structure RealRadicals : Prop where
  sqrt : ∀ x : E,0≤x→∃ a : E,0≤a∧a*a=x
  cbrt : ∀ x : E,0≤x→∃ a : E,0≤a∧a*a*a=x

theorem cardano_positive (rad : RealRadicals (E:=E)) (q : E) (q1 : 1≤q) :
    ∃ u : E,0<u∧u*u*u-u=q := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have Q0 := Preorder.lt_of_lt_of_le one q1
  have two : (0:E)<2 := by grind only
  have three : (0:E)<3 := by grind only
  have d27 : (0:E)<27 := by grind only
  have p2 := Field.IsOrdered.inv_pos_iff.mpr two
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have i27 := Field.mul_inv_cancel (Preorder.ne_of_gt d27)
  have q2 := OrderedRing.mul_le_mul_of_nonneg_right q1 (Preorder.le_of_lt Q0)
  rw [Semiring.one_mul] at q2
  let D : E := q*q-4*(27:E)⁻¹
  have D0 : 0<D := by unfold D; grind only
  obtain ⟨d,d0,de⟩ := rad.sqrt D (Preorder.le_of_lt D0)
  let A := (q+d)*(2:E)⁻¹
  let B := (q-d)*(2:E)⁻¹
  have ap : 0<A := by unfold A; exact OrderedRing.mul_pos (by grind only) p2
  obtain ⟨a,a0,ae⟩ := rad.cbrt A (Preorder.le_of_lt ap)
  have aPos : 0<a := by
    by_cases z : a=0
    · rw [z,Semiring.zero_mul,Semiring.zero_mul] at ae
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ae] at ap))
    · grind only
  let denominator := 3*a
  let b := denominator⁻¹
  have den0 : 0<denominator := OrderedRing.mul_pos three aPos
  have b0 : 0<b := Field.IsOrdered.inv_pos_iff.mpr den0
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt den0)
  have i' := Field.inv_mul_cancel (Preorder.ne_of_gt den0)
  have eqAB : A*B=(27:E)⁻¹ := by unfold A B D at *; grind only
  have denB : (denominator*denominator*denominator)*B=1 := by
    have pp : (denominator*denominator*denominator)*B=(27:E)*(A*B) := by
      unfold denominator
      rw [←ae]
      grind only
    rwa [pp,eqAB] 
  have denb : (denominator*denominator*denominator)*(b*b*b)=1 := by
    calc
      _ = (denominator*b)*(denominator*b)*(denominator*b) := by grind only
      _ = 1 := by
        change (denominator*denominator⁻¹)*(denominator*denominator⁻¹)*(denominator*denominator⁻¹)=1
        simp only [i,Semiring.mul_one]
  have bCube : b*b*b=B := by
    have n := Preorder.ne_of_gt (OrderedRing.mul_pos (OrderedRing.mul_pos den0 den0) den0)
    have p := Field.inv_mul_cancel n
    have e := denb.trans denB.symm
    grind only
  have e : (3:E)*a*b=1 := i
  have c : A+B=q := by unfold A B; grind only
  let u := a+b
  have u0 : 0<u := by unfold u; grind only
  refine ⟨u,u0,?_⟩
  have uu : u*u*u-u=a*a*a+b*b*b+(3*a*b-1)*(a+b) := by unfold u; grind only
  rw [uu,ae,bCube,e,c]
  grind only

theorem obtain_positive_scales (rad : RealRadicals (E:=E)) (q : E) (q750 : (750:E)^3≤q) :
    ∃ t u v : E, (750:E)≤t ∧ t<u ∧ 0<v ∧ t^3=q ∧ u*u*u-u=q ∧ v*v=3*u*u-4 := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have q1 : (1:E)≤q := by
    have e : (1:E)≤(750:E)^3 := by
      simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      grind only
    exact IsPreorder.le_trans _ _ _ e q750
  have q0 := Preorder.lt_of_lt_of_le one q1
  obtain ⟨t,t0,te⟩ := rad.cbrt q (Preorder.le_of_lt q0)
  obtain ⟨u,u0,ue⟩ := cardano_positive rad q q1
  have t3 : t^3=q := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using te
  have th : (750:E)≤t := by
    by_cases tf : (750:E)≤t
    · exact tf
    · have e : t<750 := by grind only
      have s := cube_increasing t 750 t0 (by grind only) e
      rw [t3] at s
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt q750 s))
  have tPos : 0<t := Preorder.lt_of_lt_of_le (by grind only) th
  have eu : u^3-u=t^3 := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,t3] using ue
  have ut := (cubic_u_window t u tPos u0 eu).1
  have u2 : (2:E)<u := Preorder.lt_of_lt_of_le (by grind only) (Preorder.le_of_lt
    (Preorder.lt_of_le_of_lt th ut))
  have big := OrderedRing.mul_lt_mul_of_pos_right u2 u0
  have V0 : 0<3*u*u-4 := by grind only
  obtain ⟨v,v0,ve⟩ := rad.sqrt (3*u*u-4) (Preorder.le_of_lt V0)
  have vv : 0<v := by
    by_cases r : v=0
    · rw [r,Semiring.zero_mul] at ve
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ve] at V0))
    · grind only
  exact ⟨t,u,v,th,ut,vv,t3,ue,ve⟩

#print axioms cardano_positive
#print axioms obtain_positive_scales

end CubicCardano750
