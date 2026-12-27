import ThinFourAnchorV2
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544Gap44AllV1
open A259544ThinFourAnchorV1
def bin (w : Nat) : Bool := (List.range' 45 (w-119)).all (fun h => rowCertified w h 44)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_120 : bin 120 = true := by decide +kernel
#print axioms batch_120

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_121 : bin 121 = true := by decide +kernel
#print axioms batch_121

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_122 : bin 122 = true := by decide +kernel
#print axioms batch_122

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_123 : bin 123 = true := by decide +kernel
#print axioms batch_123

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_124 : bin 124 = true := by decide +kernel
#print axioms batch_124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_125 : bin 125 = true := by decide +kernel
#print axioms batch_125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem batch_126 : bin 126 = true := by decide +kernel
#print axioms batch_126
theorem checked_120_126 (w h : Nat) (wl : 120 ≤ w) (wu : w ≤ 126)
    (hl : 45 ≤ h) (ht : h ≤ w-75) : rowCertified w h 44 = true := by
  have b : bin w = true := by
    have q : w=120 ∨ w=121 ∨ w=122 ∨ w=123 ∨ w=124 ∨ w=125 ∨ w=126 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact batch_120
    · exact batch_121
    · exact batch_122
    · exact batch_123
    · exact batch_124
    · exact batch_125
    · exact batch_126
  exact List.all_eq_true.mp b h (List.mem_range'.mpr ⟨h-45,by omega,by omega⟩)

theorem complete_large_gap44 {b c d x y z w : Nat}
    (lo : 44≤b) (span : b+31≤z) (hw : w≤126) (O : b+z<w)
    (S : b<c ∧ c<d ∧ d<x ∧ x<y ∧ y<z ∧ z<w) :
    ¬ PackedOuterEightV1.Good [0,b,c,d,x,y,z,w] := by
  by_cases atLeast45 : 45 ≤ b
  · exact PackedOuterEightV1.complete_large_gap_with_middle_six atLeast45 span hw O S
  · intro good
    have e : b = 44 := by omega
    subst b
    have nd : ([0,44,c,d,x,y,z,w] : List Nat).Nodup := by simp; omega
    have gg := MeanGoodPermutationV1.good_move_anchor nd good
    exact row_sound ⟨by decide,S⟩ hw gg
      (checked_120_126 w (w-z) (by omega) hw (by omega) (by omega))

#print axioms checked_120_126
#print axioms complete_large_gap44
end A259544Gap44AllV1
