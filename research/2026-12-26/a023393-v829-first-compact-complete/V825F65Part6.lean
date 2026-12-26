import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_65_36p : MixedPlan := (.joint 2 [.single 0 120462,.joint 3 11 127817 [[⟨183804,0,130126,0⟩,⟨130126,0,78897,48920⟩],[⟨191333,0,142544,0⟩,⟨142544,0,99777,48920⟩]],.single 12 127851,.single 13 127851,.joint 6 4 292349 [[⟨114006,179171,115997,176352⟩],[⟨114006,179567,115997,177199⟩]],.single 2 207462])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_36ok : checkedMixed (phaseAt 29) (fromArrays #[1163, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) x0_65_36p=true := by decide +kernel
theorem x0_65_36 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1163, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_36ok

end A023393CompactMixed
