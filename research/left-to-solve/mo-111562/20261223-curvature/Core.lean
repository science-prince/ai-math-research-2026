import Lean

namespace ChordTradeoff

theorem midpoint_parts (x h p q : Rat) :
    (x+h)*q*q-x*p*p =
      h*(q*q+p*p)/2+(x+h/2)*(q-p)*(q+p) := by grind

theorem quadratic_form (K P S m t : Rat) :
    4*K + 4*t*t*P - 4*t*S*m =
      4*(K+t*t*P-t*S*m) := by grind

theorem completed_square (K P S m : Rat) :
    4*P*K - (S*m)*(S*m) =
      4*(P*K-(S*m/2)*(S*m/2)) := by grind

theorem saturation (K P S : Rat) (hP : 0 ≤ P) (hK : 4*K ≤ 1)
    (hup : S*S ≤ 4*K*P) : S*S ≤ P := by
  have h := Rat.mul_le_mul_of_nonneg_right hK hP
  grind

theorem square_moment_identity (K P E : Rat)
    (h : 2*K = P) (hE : E = K+P) :
    27*(4*K*P*P) = 16*E*E*E := by grind

theorem quadratic_moment_identity (K P E : Rat)
    (h : K = P) (hE : E = K+P) :
    4*K*P = E*E := by grind

theorem square_first_order (R x : Rat) :
    R*R - (R-x)*(R-x) = 2*R*x-x*x := by grind

theorem square_residual (R x : Rat) :
    R*(R*R-(R-x)*(R-x)) - 2*x*(R-x)*(R-x)
        = 3*R*x*x-2*x*x*x := by grind

theorem ball_reciprocal_residual (R s : Rat) :
    R*R*(R*R-(R*R-s))-s*(R*R-s) = s*s := by grind

theorem ball_reciprocal_sign (R s : Rat) :
    0 ≤ R*R*(R*R-(R*R-s))-s*(R*R-s) := by
  rw [ball_reciprocal_residual]
  by_cases hs : 0 ≤ s
  · exact Rat.mul_nonneg hs hs
  · have hh : 0 ≤ -s := by grind
    have h := Rat.mul_nonneg hh hh
    grind

theorem chord_overlap (u b : Rat) :
    2*(u*u-b*b)-2*u*(u-b) = 2*b*(u-b) := by grind

theorem chord_overlap_bound (u b : Rat) (hb : 0 ≤ b) (hbu : b ≤ u) :
    2*u*(u-b) ≤ 2*(u*u-b*b) := by
  have hh : 0 ≤ u-b := by grind
  have h := Rat.mul_nonneg hb hh
  have h' := chord_overlap u b
  grind

#print axioms midpoint_parts
#print axioms quadratic_form
#print axioms completed_square
#print axioms saturation
#print axioms square_moment_identity
#print axioms quadratic_moment_identity
#print axioms square_first_order
#print axioms square_residual
#print axioms ball_reciprocal_residual
#print axioms ball_reciprocal_sign
#print axioms chord_overlap
#print axioms chord_overlap_bound

end ChordTradeoff

