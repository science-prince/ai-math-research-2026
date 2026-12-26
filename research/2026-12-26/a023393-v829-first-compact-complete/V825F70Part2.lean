import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_70_14p : MixedPlan := (.flat (.cycle 0 [1153589,2710074,675547,480254]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_14ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 2928, 3107, 3195, 3195, 3785]) x0_70_14p=true := by decide +kernel
theorem x0_70_14 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 2928, 3107, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_14ok

def x0_70_17p : MixedPlan := (.joint 8 [.single 9 127851,.joint 3 0 115159 [[⟨0,127065,0,115159⟩,⟨0,115159,30346,95389⟩],[⟨0,140434,0,130126⟩,⟨0,130126,30346,113606⟩]],.joint 2 5 339637 [[⟨153587,210069,130814,208823⟩],[⟨164062,210069,143723,208823⟩]],.joint 6 7 292947 [[⟨179540,114006,176950,115997⟩],[⟨179567,114006,177199,115997⟩]],.single 8 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_17ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 2981, 3048, 3195, 3195, 3785]) x0_70_17p=true := by decide +kernel
theorem x0_70_17 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 2981, 3048, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_17ok

def x0_70_19p : MixedPlan := (.split 0 1144 (.flat (.cycle 4 [1710335,1213311,2707467,677180,2193367])) (.flat (.cycle 4 [1710335,104829,1112347,2707467,675547,2192042])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_19ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3048, 3114, 3195, 3785]) x0_70_19p=true := by decide +kernel
theorem x0_70_19 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3048, 3114, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_19ok

end A023393CompactMixed
