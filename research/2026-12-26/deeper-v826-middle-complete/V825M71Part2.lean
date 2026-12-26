import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_71_13p : MixedPlan := (.flat (.cycle 0 [1154390,2710705,674591,474039]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_13ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1600, 2821, 2976, 3022, 3113, 3785] #[1200, 1700, 2926, 3090, 3183, 3183, 3793]) x1_71_13p=true := by decide +kernel
theorem x1_71_13 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2976, 3022, 3113, 3785] #[1200, 1700, 2926, 3090, 3183, 3183, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_13ok

def x1_71_16p : MixedPlan := (.flat (.cycle 4 [1709380,1211818,2708055,678069,2194388]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_16ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1627, 2926, 2976, 3022, 3113, 3785] #[1163, 1700, 3031, 3090, 3102, 3183, 3793]) x1_71_16p=true := by decide +kernel
theorem x1_71_16 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3022, 3113, 3785] #[1163, 1700, 3031, 3090, 3102, 3183, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_16ok

def x1_71_19p : MixedPlan := (.flat (.cycle 0 [1132197,2709449,678069,490034]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_19ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1663, 2978, 3090, 3183, 3183, 3793]) x1_71_19p=true := by decide +kernel
theorem x1_71_19 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1663, 2978, 3090, 3183, 3183, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_19ok

end A023393CompactMixed
