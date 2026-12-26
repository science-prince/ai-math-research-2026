import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_65_1p : MixedPlan := (.flat (.cycle 4 [1213339,246571,974040,2174594]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_65_1ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 2612, 3090, 3183, 3183, 3793]) x1_65_1p=true := by decide +kernel
theorem x1_65_1 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 2612, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False :=
  mixed_closed p x1_65_1ok

def x1_65_3p : MixedPlan := (.flat (.cycle 4 [1212093,158012,1658015,2712096,674591,2174594]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_65_3ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 2862, 3183, 3183, 3793]) x1_65_3p=true := by decide +kernel
theorem x1_65_3 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 2862, 3183, 3183, 3793]) (phaseAt 29) m θ) : False :=
  mixed_closed p x1_65_3ok

def x1_65_5p : MixedPlan := (.flat (.cycle 4 [1212889,174867,974040,2174594]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_65_5ok : checkedMixed (phaseAt 29) (fromArrays #[1053, 1600, 2612, 2862, 2862, 3113, 3785] #[1200, 1700, 2821, 3090, 3183, 3183, 3793]) x1_65_5p=true := by decide +kernel
theorem x1_65_5 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2862, 2862, 3113, 3785] #[1200, 1700, 2821, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False :=
  mixed_closed p x1_65_5ok

end A023393CompactMixed
