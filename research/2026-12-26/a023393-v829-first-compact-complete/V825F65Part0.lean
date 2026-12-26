import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_65_1p : MixedPlan := (.flat (.cycle 6 [2172986,1212045,246263,974040,3000006]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_1ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) x0_65_1p=true := by decide +kernel
theorem x0_65_1 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_1ok

def x0_65_3p : MixedPlan := (.flat (.cycle 6 [2172986,1211279,154107,1654110,2711282,3176956]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_3ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) x0_65_3p=true := by decide +kernel
theorem x0_65_3 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_3ok

def x0_65_5p : MixedPlan := (.flat (.cycle 6 [2173934,1212186,174076,974040,3000006]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_5ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 2823, 3107, 3195, 3195, 3785]) x0_65_5p=true := by decide +kernel
theorem x0_65_5 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 2823, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_5ok

end A023393CompactMixed
