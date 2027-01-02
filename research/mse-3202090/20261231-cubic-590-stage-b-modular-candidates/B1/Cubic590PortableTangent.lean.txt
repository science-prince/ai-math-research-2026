import Init
namespace Cubic590PortableTangent
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

structure LogLaws (ln : E→E) : Prop where
  multiply : ∀ a b,0<a→0<b→ln (a*b)=ln a+ln b
  sub_one_upper : ∀ a,0<a→ln a≤a-1

theorem log_tangent (ln : E→E) (h : LogLaws ln) (u v : E) (up : 0<u) (vp : 0<v) :
    ln v≤ln u+v*u⁻¹-1 := by
  have zpos := OrderedRing.mul_pos vp (Field.IsOrdered.inv_pos_iff.mpr up)
  have m := h.multiply (v*u⁻¹) u zpos up
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt up),Semiring.mul_one] at m
  have b := h.sub_one_upper _ zpos
  grind only

theorem quadratic_vertex (B C v : E) (cp : 0<C) :
    B*v-C*v^2≤B^2*((4*C)⁻¹) := by
  let t := B-2*C*v
  let den := 4*C
  have denp : 0<den := OrderedRing.mul_pos (by grind only : (0:E)<4) cp
  have ic := Field.inv_mul_cancel (Preorder.ne_of_gt denp)
  have nonneg : 0≤t*t := by
    by_cases h : 0≤t
    · exact OrderedRing.mul_nonneg h h
    · have e : t<0 := by grind only
      exact Preorder.le_of_lt (OrderedRing.mul_pos_of_neg_of_neg e e)
  have h : B^2-(B*v-C*v^2)*den=t*t := by dsimp only [den,t]; grind only
  change B*v-C*v^2≤B^2*den⁻¹
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denp).mp
  rw [Semiring.mul_assoc,ic,Semiring.mul_one]
  grind only


noncomputable def clippedParabolic (B C : E) : E := by
  classical
  exact if B≤0 then 0 else if B≤2*C then B^2*((4*C)⁻¹) else B-C

theorem clipped_parabolic_max (B C v : E) (Cp : 0<C) (vn : 0≤v) (v1 : v≤1) :
    B*v-C*v^2≤clippedParabolic B C := by
  classical
  unfold clippedParabolic
  by_cases h : B≤0
  · rw [if_pos h]
    have t := OrderedRing.mul_le_mul_of_nonneg_right h vn
    have z := OrderedRing.mul_nonneg (Preorder.le_of_lt Cp) (OrderedRing.mul_nonneg vn vn)
    grind only
  · rw [if_neg h]
    by_cases h₂ : B≤2*C
    · rw [if_pos h₂]
      exact quadratic_vertex B C v Cp
    · rw [if_neg h₂]
      have m := OrderedRing.mul_le_mul_of_nonneg_left (by grind only : 1+v≤2) (Preorder.le_of_lt Cp)
      have a : 0≤ B-C*(1+v) := by grind only
      have t := OrderedRing.mul_nonneg (by grind only : 0≤1-v) a
      have h := (show B-C-(B*v-C*v^2)=(1-v)*(B-C*(1+v)) by grind only)
      grind only

theorem joint_row_clipped_potential (ln : E→E) (laws : LogLaws ln)
    (d lin C v u U : E) (dn : 0≤d) (cp : 0<C)
    (vp : 0<v) (v1 : v≤1) (up : 0<u) (logCap : ln u≤U) :
    2*d*ln v+lin*v-C*v^2 ≤
      2*d*(U-1)+clippedParabolic (lin+2*d*u⁻¹) C := by
  have t := log_tangent ln laws u v up vp
  have e : ln v≤U+v*u⁻¹-1 := by grind only
  have a := OrderedRing.mul_le_mul_of_nonneg_left e
    (OrderedRing.mul_nonneg (by grind only : (0:E)≤2) dn)
  have b := clipped_parabolic_max (lin+2*d*u⁻¹) C v cp (Preorder.le_of_lt vp) v1
  grind only

#print axioms log_tangent
#print axioms quadratic_vertex
#print axioms clipped_parabolic_max
#print axioms joint_row_clipped_potential

end Cubic590PortableTangent
