import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_70_25p : MixedPlan := (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 246153 [[⟨50372,195781,64409,182318⟩],[⟨50372,199078,64409,186270⟩]],.joint 4 8 245497 [[⟨197830,47667,182318,64409⟩],[⟨201031,47667,186270,64409⟩]],.single 9 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_70_25ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1663, 2926, 2976, 3102, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) x1_70_25p=true := by decide +kernel
theorem x1_70_25 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1663, 2926, 2976, 3102, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 34) m θ) : False :=
  mixed_closed p x1_70_25ok

def x1_70_26p : MixedPlan := (.joint 8 [.single 9 127851,.joint 3 0 130126 [[⟨0,145746,0,130126⟩,⟨0,130126,44486,90204⟩],[⟨0,156482,0,142544⟩,⟨0,142544,44486,108658⟩]],.joint 2 5 329936 [[⟨164787,210700,121886,208050⟩],[⟨173790,210700,135313,208050⟩]],.joint 6 7 292814 [[⟨176950,115997,176481,116333⟩],[⟨177185,115997,176750,116333⟩]],.single 8 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_70_26ok : checkedMixed (phaseAt 34) (fromArrays #[1163, 1600, 2926, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) x1_70_26p=true := by decide +kernel
theorem x1_70_26 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1163, 1600, 2926, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 34) m θ) : False :=
  mixed_closed p x1_70_26ok

end A023393CompactMixed
