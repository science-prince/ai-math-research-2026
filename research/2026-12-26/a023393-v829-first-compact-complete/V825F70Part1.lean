import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_70_7p : MixedPlan := (.flat (.cycle 4 [1713902,1213901,2707493,671960,2205130]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_7ok : checkedMixed (phaseAt 34) (fromArrays #[1053, 1600, 2823, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3033, 3195, 3785]) x0_70_7p=true := by decide +kernel
theorem x0_70_7 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3033, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_7ok

def x0_70_9p : MixedPlan := (.split 4 3114 (.flat (.cycle 4 [1708369,1211057,2707467,678636,2194549])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 245056 [[⟨50610,194545,66421,178635⟩],[⟨50610,198900,66421,184002⟩]],.joint 4 8 245056 [[⟨194545,50610,178635,66421⟩],[⟨198900,50610,184002,66421⟩]],.single 9 127851]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_9ok : checkedMixed (phaseAt 34) (fromArrays #[1053, 1600, 2823, 2871, 3033, 3113, 3740] #[1126, 1700, 3034, 3107, 3195, 3195, 3785]) x0_70_9p=true := by decide +kernel
theorem x0_70_9 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 3033, 3113, 3740] #[1126, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_9ok

def x0_70_12p : MixedPlan := (.flat (.cycle 6 [2176356,1708627,127065,1127067,2708629,3176956]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_12ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1627, 2823, 2871, 3033, 3113, 3740] #[1163, 1700, 3034, 2989, 3195, 3195, 3785]) x0_70_12p=true := by decide +kernel
theorem x0_70_12 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2823, 2871, 3033, 3113, 3740] #[1163, 1700, 3034, 2989, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_12ok

end A023393CompactMixed
