import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_70_1p : MixedPlan := (.flat (.cycle 0 [1246573,2713342,674591,474039]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_70_1ok : checkedMixed (phaseAt 34) (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 2612, 3090, 3183, 3183, 3793]) x1_70_1p=true := by decide +kernel
theorem x1_70_1 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 2612, 3090, 3183, 3183, 3793]) (phaseAt 34) m θ) : False :=
  mixed_closed p x1_70_1ok

def x1_70_3p : MixedPlan := (.flat (.cycle 4 [1712094,158012,1158014,2712096,674591,2174594]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_70_3ok : checkedMixed (phaseAt 34) (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 2862, 3183, 3183, 3793]) x1_70_3p=true := by decide +kernel
theorem x1_70_3 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 2862, 3183, 3183, 3793]) (phaseAt 34) m θ) : False :=
  mixed_closed p x1_70_3ok

def x1_70_5p : MixedPlan := (.flat (.cycle 0 [1174869,2712892,674591,474039]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_70_5ok : checkedMixed (phaseAt 34) (fromArrays #[1053, 1600, 2612, 2862, 2862, 3113, 3785] #[1200, 1700, 2821, 3090, 3183, 3183, 3793]) x1_70_5p=true := by decide +kernel
theorem x1_70_5 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2862, 2862, 3113, 3785] #[1200, 1700, 2821, 3090, 3183, 3183, 3793]) (phaseAt 34) m θ) : False :=
  mixed_closed p x1_70_5ok

end A023393CompactMixed
