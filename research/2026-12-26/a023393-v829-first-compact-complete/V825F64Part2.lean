import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_64_14p : MixedPlan := (.flat (.cycle 1 [2175550,1210071,153587,980255]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_64_14ok : checkedMixed (phaseAt 28) (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 2928, 3107, 3195, 3195, 3785]) x0_64_14p=true := by decide +kernel
theorem x0_64_14 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 2928, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False :=
  mixed_closed p x0_64_14ok

def x0_64_17p : MixedPlan := (.flat (.cycle 1 [2175550,1208825,130814,990035]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_64_17ok : checkedMixed (phaseAt 28) (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1663, 2981, 3107, 3195, 3195, 3785]) x0_64_17p=true := by decide +kernel
theorem x0_64_17 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1663, 2981, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False :=
  mixed_closed p x0_64_17ok

def x0_64_19p : MixedPlan := (.split 0 1144 (.flat (.cycle 4 [1210781,103721,993527,2193367])) (.flat (.cycle 4 [1210781,112345,990035,2192042])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_64_19ok : checkedMixed (phaseAt 28) (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1663, 3034, 3107, 3114, 3195, 3785]) x0_64_19p=true := by decide +kernel
theorem x0_64_19 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1663, 3034, 3107, 3114, 3195, 3785]) (phaseAt 28) m θ) : False :=
  mixed_closed p x0_64_19ok

end A023393CompactMixed
