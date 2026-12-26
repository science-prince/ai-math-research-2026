import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_65_22p : MixedPlan := (.flat (.cycle 6 [2176959,1208171,122865,994864,3000006]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_22ok : checkedMixed (phaseAt 29) (fromArrays #[1137, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1645, 3007, 3107, 3195, 3195, 3785]) x0_65_22p=true := by decide +kernel
theorem x0_65_22 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1137, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1645, 3007, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_22ok

def x0_65_23p : MixedPlan := (.split 3 3057 (.split 1 1636 (.split 2 3020 (.flat (.cycle 6 [2176959,1207834,121893,997297,3000006])) (.joint 9 [.joint 2 0 135571 [[⟨13678,121893,23598,115007⟩],[⟨13678,126979,23598,120462⟩]],.joint 3 11 135571 [[⟨121893,13678,102779,33940⟩],[⟨126979,13678,108990,33940⟩]],.single 12 127851,.joint 5 1 241967 [[⟨50610,192038,66421,175546⟩],[⟨50610,192960,66421,176683⟩]],.joint 4 8 241967 [[⟨192038,50610,175546,66421⟩],[⟨192960,50610,176683,66421⟩]],.single 9 127851])) (.split 2 3020 (.split 0 1150 (.split 0 1143 (.flat (.cycle 4 [1207834,116430,998666,2177306])) (.flat (.cycle 6 [2176959,1207834,119002,997328,3000006]))) (.flat (.cycle 6 [2176959,1207834,121893,994864,3000006]))) (.joint 9 [.joint 2 0 130108 [[⟨13678,116430,23598,109112⟩],[⟨13678,126979,23598,120462⟩]],.joint 3 11 129914 [[⟨116430,13678,95974,33940⟩],[⟨126979,13678,108990,33940⟩]],.single 12 127851,.joint 5 1 243104 [[⟨50610,192960,66421,176683⟩],[⟨50610,193860,66421,177791⟩]],.joint 4 8 243104 [[⟨192960,50610,176683,66421⟩],[⟨193860,50610,177791,66421⟩]],.single 9 127851]))) (.joint 2 [.joint 3 11 246913 [[⟨213910,33940,211908,48920⟩],[⟨212973,33940,211055,48920⟩]],.single 12 127851,.single 13 127851,.joint 6 4 292952 [[⟨114006,179542,115997,176955⟩],[⟨114006,179567,115997,177199⟩]],.single 2 207462]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_23ok : checkedMixed (phaseAt 29) (fromArrays #[1137, 1627, 3007, 2989, 3114, 3114, 3740] #[1163, 1645, 3034, 3107, 3195, 3195, 3785]) x0_65_23p=true := by decide +kernel
theorem x0_65_23 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1137, 1627, 3007, 2989, 3114, 3114, 3740] #[1163, 1645, 3034, 3107, 3195, 3195, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_23ok

def x0_65_27p : MixedPlan := (.flat (.cycle 4 [1209172,1713312,2708762,686067,2186070]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_65_27ok : checkedMixed (phaseAt 29) (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1654, 3034, 3048, 3195, 3154, 3785]) x0_65_27p=true := by decide +kernel
theorem x0_65_27 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1654, 3034, 3048, 3195, 3154, 3785]) (phaseAt 29) m θ) : False :=
  mixed_closed p x0_65_27ok

end A023393CompactMixed
