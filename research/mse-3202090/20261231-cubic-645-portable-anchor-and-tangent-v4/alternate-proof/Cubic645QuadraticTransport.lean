import Init

namespace Cubic645QuadraticTransport
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem tangent_to_affine (l a z d w c v : F)
    (h : 2*d*l≤2*d*(a+v*z-1)) :
    2*d*l+w*v-c*v^2≤2*d*(a-1)+(w+2*d*z)*v-c*v^2 := by
  let t := w*v-c*v^2
  have h' := OrderedAdd.add_le_add h (IsPreorder.le_refl t)
  have l_eq : 2*d*l+t=2*d*l+w*v-c*v^2 := by dsimp only [t]; grind only
  have r_eq : 2*d*(a+v*z-1)+t=2*d*(a-1)+(w+2*d*z)*v-c*v^2 := by
    dsimp only [t]
    grind only
  rw [l_eq,r_eq] at h'
  exact h'

theorem complete_square (b c v : F) (hc : 0<c) :
    b*v-c*v^2≤b^2*(4*c)⁻¹ := by
  have C : 0<4*c := OrderedRing.mul_pos (show (0:F)<4 by grind only) hc
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right C).mp
  have h : (b^2*(4*c)⁻¹)*(4*c)=b^2 := by
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt C),Semiring.mul_one]
  rw [h]
  have ring_identity : b^2=(b*v-c*v^2)*(4*c)+(2*c*v-b)^2 := by grind only
  rw [ring_identity]
  have sq : 0≤(2*c*v-b)^2 := OrderedRing.sq_nonneg
  have H := OrderedAdd.add_le_add (IsPreorder.le_refl ((b*v-c*v^2)*(4*c))) sq
  rwa [Semiring.add_zero] at H

theorem tangent_quadratic_upper (l a z d w c v : F) (hd : 0≤d) (hc : 0<c)
    (h : l≤a+v*z-1) :
    2*d*l+w*v-c*v^2≤2*d*(a-1)+(w+2*d*z)^2*(4*c)⁻¹ := by
  have m : 0≤2*d := OrderedRing.mul_nonneg (show (0:F)≤2 by grind only) hd
  have L := tangent_to_affine l a z d w c v (OrderedRing.mul_le_mul_of_nonneg_left h m)
  have Q := complete_square (w+2*d*z) c v hc
  have e : 2*d*(a-1)+(w+2*d*z)*v-c*v^2=2*d*(a-1)+((w+2*d*z)*v-c*v^2) := by grind only
  rw [e] at L
  exact IsPreorder.le_trans _ _ _ L (OrderedAdd.add_le_add (IsPreorder.le_refl _) Q)

#print axioms tangent_to_affine
#print axioms complete_square
#print axioms tangent_quadratic_upper
end Cubic645QuadraticTransport
