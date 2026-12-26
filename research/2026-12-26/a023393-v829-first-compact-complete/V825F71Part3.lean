import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x0_71_22p : MixedPlan := (.split 3 3018 (.flat (.cycle 6 [2176959,1707887,117441,1117443,2707889,3176961])) (.split 0 1150 (.split 1 1640 (.joint 9 [.joint 3 0 131968 [[⟨11566,120402,30346,104829⟩],[⟨11566,122848,30346,107718⟩]],.single 1 498700,.joint 4 8 243104 [[⟨192960,50610,176683,66421⟩],[⟨193363,50610,177179,66421⟩]],.single 9 127851]) (.split 0 1143 (.split 0 1140 (.joint 9 [.joint 3 0 129007 [[⟨11566,117441,30346,101306⟩],[⟨11566,118725,30346,102837⟩]],.single 1 499241,.joint 4 8 243968 [[⟨193662,50610,177547,66421⟩],[⟨193860,50610,177791,66421⟩]],.single 9 127851]) (.joint 9 [.joint 3 0 130291 [[⟨11566,118725,30346,102837⟩],[⟨11566,119986,30346,104336⟩]],.single 1 498665,.joint 4 8 243723 [[⟨193463,50610,177302,66421⟩],[⟨193860,50610,177791,66421⟩]],.single 9 127851])) (.joint 9 [.joint 3 0 131552 [[⟨11566,119986,30346,104336⟩],[⟨11566,122848,30346,107718⟩]],.single 1 497327,.joint 4 8 243600 [[⟨193363,50610,177179,66421⟩],[⟨193860,50610,177791,66421⟩]],.single 9 127851]))) (.joint 8 [.single 9 127851,.joint 3 0 134414 [[⟨11566,122848,30346,107718⟩],[⟨11566,127885,30346,113606⟩]],.joint 2 5 322469 [[⟨139443,208823,115007,207462⟩],[⟨143723,208823,120462,207462⟩]],.joint 6 7 292952 [[⟨179542,114006,176955,115997⟩],[⟨179567,114006,177199,115997⟩]],.single 8 127851])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_71_22ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1645, 3034, 3048, 3195, 3195, 3785]) x0_71_22p=true := by decide +kernel
theorem x0_71_22 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1645, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False :=
  mixed_closed p x0_71_22ok

def x0_71_24p : MixedPlan := (.flat (.cycle 4 [1708760,1213311,2709175,686067,2186070]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_71_24ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3048, 3195, 3154, 3785]) x0_71_24p=true := by decide +kernel
theorem x0_71_24 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3048, 3195, 3154, 3785]) (phaseAt 35) m θ) : False :=
  mixed_closed p x0_71_24ok

def x0_71_28p : MixedPlan := (.flat (.cycle 4 [1707887,114805,1114807,2707889,677792,2177795]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x0_71_28ok : checkedMixed (phaseAt 35) (fromArrays #[1131, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1649, 3034, 3018, 3195, 3195, 3785]) x0_71_28p=true := by decide +kernel
theorem x0_71_28 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1131, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1649, 3034, 3018, 3195, 3195, 3785]) (phaseAt 35) m θ) : False :=
  mixed_closed p x0_71_28ok

end A023393CompactMixed
