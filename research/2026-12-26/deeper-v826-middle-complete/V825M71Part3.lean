import V824MixedRoute
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

def x1_71_21p : MixedPlan := (.split 2 3004 (.flat (.cycle 0 [1124309,2708779,678069,494863])) (.split 3 3047 (.split 3 3025 (.flat (.cycle 4 [1708216,113866,1113868,2708218,678069,2178072])) (.joint 6 [.single 7 115997,.single 8 127851,.single 9 127851,.joint 3 0 131749 [[⟨17883,113866,29918,101882⟩],[⟨17883,124687,29918,114109⟩]],.single 2 110718,.joint 5 1 386118 [[⟨211754,192234,208774,178068⟩],[⟨211754,194052,208774,180246⟩],[⟨210913,192234,208050,178068⟩],[⟨210913,194052,208050,180246⟩]],.single 6 0])) (.joint 6 [.single 7 115997,.single 8 127851,.single 9 127851,.joint 3 2 243371 [[⟨29918,214404,44486,212695⟩],[⟨29918,213453,44486,211816⟩]],.joint 5 1 386118 [[⟨211754,192234,208774,178068⟩],[⟨211754,194052,208774,180246⟩],[⟨210913,192234,208050,178068⟩],[⟨210913,194052,208050,180246⟩]],.single 6 0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_21ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1627, 2978, 2978, 3102, 3113, 3785] #[1163, 1645, 3031, 3090, 3183, 3183, 3793]) x1_71_21p=true := by decide +kernel
theorem x1_71_21 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2978, 2978, 3102, 3113, 3785] #[1163, 1645, 3031, 3090, 3183, 3183, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_21ok

def x1_71_23p : MixedPlan := (.flat (.cycle 4 [1707700,1211818,2709508,687253,2187256]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_23ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1645, 2978, 2978, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3148, 3793]) x1_71_23p=true := by decide +kernel
theorem x1_71_23 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2978, 2978, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3148, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_23ok

def x1_71_24p : MixedPlan := (.split 1 1654 (.split 2 3004 (.flat (.cycle 0 [1119752,2708779,680247,492442])) (.split 3 3047 (.split 1 1649 (.split 4 3142 (.split 4 3122 (.flat (.cycle 4 [1710056,1213455,2708055,680247,2192326])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 244655 [[⟨57959,187252,64409,180246⟩],[⟨57959,187681,64409,180715⟩]],.joint 4 8 244781 [[⟨192322,52459,188432,56751⟩],[⟨192723,52459,188854,56751⟩]],.single 9 127851])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 244655 [[⟨57959,187252,64409,180246⟩],[⟨57959,187681,64409,180715⟩]],.joint 4 8 244655 [[⟨188432,56751,180246,64409⟩],[⟨188854,56751,180715,64409⟩]],.single 9 127851])) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 245124 [[⟨57959,187681,64409,180715⟩],[⟨57959,188211,64409,181295⟩]],.joint 4 8 244197 [[⟨196530,47667,180715,64409⟩],[⟨197000,47667,181295,64409⟩]],.single 9 127851])) (.flat (.cycle 6 [3616004,4127859,4627860,1529921,1211818,2708055,680247,3000006])))) (.joint 9 [.single 10 127851,.single 11 127851,.single 12 127851,.joint 5 1 245704 [[⟨57959,188211,64409,181295⟩],[⟨57959,189147,64409,182318⟩]],.joint 4 8 244667 [[⟨197000,47667,181295,64409⟩],[⟨197830,47667,182318,64409⟩]],.single 9 127851]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 11000000 in
private theorem x1_71_24ok : checkedMixed (phaseAt 35) (fromArrays #[1126, 1645, 2978, 2978, 3102, 3148, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) x1_71_24p=true := by decide +kernel
theorem x1_71_24 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2978, 2978, 3102, 3148, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 35) m θ) : False :=
  mixed_closed p x1_71_24ok

end A023393CompactMixed
