import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_65_33p : MixedPlan := (.joint 4 [.single 2 207462,.joint 3 11 243655 [[⟨215152,30346,212703,48920⟩],[⟨213309,30346,211055,48920⟩]],.single 12 127851,.joint 5 1 244212 [[⟨50610,193860,66421,177791⟩],[⟨50610,194738,66421,178873⟩]],.single 4 177791])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_33ok : checkedMixed (phaseAt 29) (fromArrays #[1126, 1645, 2981, 3048, 3114, 3114, 3740] #[1163, 1654, 3034, 3107, 3195, 3195, 3785]) x0_65_33p=true := by decide +kernel
theorem x0_65_33 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 3048, 3114, 3114, 3740] #[1163, 1654, 3034, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_33ok

def x0_65_34p : MixedPlan := (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 245294 [[⟨50610,194738,66421,178873⟩],[⟨50610,195594,66421,179928⟩]],.joint 4 8 245294 [[⟨194738,50610,178873,66421⟩],[⟨195594,50610,179928,66421⟩]],.single 9 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_34ok : checkedMixed (phaseAt 29) (fromArrays #[1126, 1654, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) x0_65_34p=true := by decide +kernel
theorem x0_65_34 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1654, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_34ok

def x0_65_35p : MixedPlan := (.split 4 3114 (.flat (.cycle 4 [1210781,1711058,2705411,679929,2195598])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 246204 [[⟨50610,195594,66421,179928⟩],[⟨50610,198900,66421,184002⟩]],.joint 4 8 246204 [[⟨195594,50610,179928,66421⟩],[⟨198900,50610,184002,66421⟩]],.single 9 127851]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_35ok : checkedMixed (phaseAt 29) (fromArrays #[1126, 1663, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) x0_65_35p=true := by decide +kernel
theorem x0_65_35 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1663, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_35ok

end A023393CompactMixed
