import Init
set_option maxHeartbeats 450000
namespace CubicMoment675Integer

theorem compare_full_rect_coefficients (R S m : Int)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    43*(m*m*(R*R-1)+(S*S-1))≤
      45*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤m := by omega
  have A0 : 0≤A := Int.mul_nonneg (by omega) m0
  have B0 : 0≤B := by unfold B; omega
  have ab : B≤A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤(m*m)*((R-1)*(2*R-88)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤(S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤86*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤B*(90*A-84*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      45*(A+B)*(A+B)-43*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-88))+86*((S-1)*(S-2))+B*(90*A-84*B) := by
    unfold A B
    grind only
  change 43*(m*m*(R*R-1)+(S*S-1))≤45*(A+B)*(A+B)
  omega

theorem bound_selected_with_rect_identity (R S m full selected : Int)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) (hsel : selected≤full)
    (hfull : 3*full=R*S*(m*m*(R*R-1)+(S*S-1))) :
    129*selected≤45*R*S*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  have t := compare_full_rect_coefficients R S m hR hS hSm
  have h := Int.mul_le_mul_of_nonneg_left t (Int.mul_nonneg (by omega) (by omega) : 0≤R*S)
  have e : 129*full=(R*S)*(43*(m*m*(R*R-1)+(S*S-1))) := by grind only
  calc
    _ ≤ 129*full := by omega
    _ = _ := e
    _ ≤ (R*S)*(45*((R-1)*m+(S-1))*((R-1)*m+(S-1))) := h
    _ = _ := by grind only

theorem exact_boundary_sharp :
   43*((17:Int)*17*(44*44-1)+(1*1-1))=45*((44-1)*17+(1-1))*((44-1)*17+(1-1)) := by
  decide +kernel

#print axioms compare_full_rect_coefficients
#print axioms bound_selected_with_rect_identity
#print axioms exact_boundary_sharp
end CubicMoment675Integer
