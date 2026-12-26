import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_64_7p : MixedPlan := (.flat (.cycle 4 [1214710,1714711,2708299,674591,2207229]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_64_7ok : checkedMixed (phaseAt 28) (fromArrays #[1053, 1600, 2821, 2862, 2862, 3113, 3785] #[1200, 1700, 3031, 3090, 3022, 3183, 3793]) x1_64_7p=true := by decide +kernel
theorem x1_64_7 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 2862, 3113, 3785] #[1200, 1700, 3031, 3090, 3022, 3183, 3793]) (phaseAt 28) m θ) : False :=
  mixed_closed p x1_64_7ok

def x1_64_9p : MixedPlan := (.split 4 3102 (.flat (.cycle 1 [2196817,1211350,1711819,2706374,681065])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 245107 [[⟨50372,194735,64409,181064⟩],[⟨50372,199078,64409,186270⟩]],.joint 4 8 244480 [[⟨196813,47667,181064,64409⟩],[⟨201031,47667,186270,64409⟩]],.single 9 127851]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_64_9ok : checkedMixed (phaseAt 28) (fromArrays #[1053, 1600, 2821, 2862, 3022, 3113, 3785] #[1126, 1700, 3031, 3090, 3183, 3183, 3793]) x1_64_9p=true := by decide +kernel
theorem x1_64_9 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 3022, 3113, 3785] #[1126, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False :=
  mixed_closed p x1_64_9ok

def x1_64_11p : MixedPlan := (.flat (.cycle 6 [2175729,1209496,133109,1633112,2709499,3176487]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_64_11ok : checkedMixed (phaseAt 28) (fromArrays #[1126, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 2976, 3183, 3183, 3793]) x1_64_11p=true := by decide +kernel
theorem x1_64_11 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 2976, 3183, 3183, 3793]) (phaseAt 28) m θ) : False :=
  mixed_closed p x1_64_11ok

end A023393CompactMixed
