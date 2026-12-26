import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_70_32p : MixedPlan := (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 246204 [[⟨50610,195594,66421,179928⟩],[⟨50610,198900,66421,184002⟩]],.joint 4 8 246204 [[⟨195594,50610,179928,66421⟩],[⟨198900,50610,184002,66421⟩]],.single 9 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_32ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1663, 2981, 2989, 3114, 3114, 3740] #[1163, 1700, 3034, 3048, 3195, 3195, 3785]) x0_70_32p=true := by decide +kernel
theorem x0_70_32 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1663, 2981, 2989, 3114, 3114, 3740] #[1163, 1700, 3034, 3048, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_32ok

def x0_70_33p : MixedPlan := (.split 5 3154 (.joint 8 [.single 9 127851,.joint 3 2 243655 [[⟨30346,216888,48920,214242⟩],[⟨30346,213309,48920,211055⟩]],.single 5 209170,.joint 6 7 292947 [[⟨179540,114006,176950,115997⟩],[⟨179596,114006,177119,115997⟩]],.single 8 127851]) (.split 5 3174 (.joint 8 [.single 9 127851,.joint 3 2 243655 [[⟨30346,216888,48920,214242⟩],[⟨30346,213309,48920,211055⟩]],.single 5 208344,.joint 6 7 293116 [[⟨179596,114006,177119,115997⟩],[⟨179592,114006,177169,115997⟩]],.single 8 127851]) (.split 6 3762 (.joint 8 [.single 9 127851,.joint 3 2 243655 [[⟨30346,216888,48920,214242⟩],[⟨30346,213309,48920,211055⟩]],.single 5 207462,.joint 6 7 293419 [[⟨179592,114006,178417,115002⟩],[⟨179567,114006,178419,115002⟩]],.single 8 127851]) (.joint 6 [.single 7 115002,.single 8 127851,.single 9 127851,.joint 3 2 243655 [[⟨30346,216888,48920,214242⟩],[⟨30346,213309,48920,211055⟩]],.joint 5 13 271182 [[⟨211089,62838,210069,66421⟩],[⟨208344,62838,207462,66421⟩]],.single 6 115002]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_33ok : checkedMixed (phaseAt 34) (fromArrays #[1126, 1627, 2928, 3048, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) x0_70_33p=true := by decide +kernel
theorem x0_70_33 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 3048, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_33ok

def x0_70_34p : MixedPlan := (.joint 8 [.single 9 127851,.joint 3 0 127817 [[⟨0,183804,0,130126⟩,⟨0,130126,48920,78897⟩],[⟨0,191333,0,142544⟩,⟨0,142544,48920,99777⟩]],.joint 2 5 327924 [[⟨199202,212184,120462,207462⟩],[⟨205678,212184,134074,207462⟩]],.joint 6 7 292947 [[⟨179540,114006,176950,115997⟩],[⟨179567,114006,177199,115997⟩]],.single 8 127851])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_70_34ok : checkedMixed (phaseAt 34) (fromArrays #[1163, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) x0_70_34p=true := by decide +kernel
theorem x0_70_34 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1163, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 34) m θ) : False :=
  mixed_closed p x0_70_34ok

end A023393CompactMixed
