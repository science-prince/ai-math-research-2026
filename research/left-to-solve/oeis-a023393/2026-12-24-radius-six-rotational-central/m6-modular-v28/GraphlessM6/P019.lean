import GraphlessM6.Base
namespace A023393M6
noncomputable section
open A023393M5
def pieceB152 : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3800,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT152: TickTable := .node ⟨3800,5013,116621⟩ (.empty) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT152_valid : tableOK pieceT152 = true := by decide +kernel
def pieceTree152 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree152_ok : check6 pieceT152 pieceB152 pieceTree152 = true := by decide +kernel
theorem pieceQ152 : NoBox pieceB152 := check6_sound pieceT152 pieceTree152 pieceT152_valid pieceB152 pieceTree152_ok
def pieceB153 : Box := ⟨fun i => (#[1000,2200,2200,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[3400,3400,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT153: TickTable := .node ⟨2800,3400,200103⟩ (.node ⟨2500,3200,214899⟩ (.node ⟨2200,3200,211667⟩ (.node ⟨1900,3400,167601⟩ (.node ⟨1600,3400,119678⟩ (.node ⟨1600,3000,211374⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,3000,232231⟩ (.node ⟨2200,2800,251149⟩ (.empty) (.empty)) (.empty))) (.node ⟨2200,3800,133073⟩ (.node ⟨2200,3600,163333⟩ (.node ⟨2200,3400,188979⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,4000,93882⟩ (.empty) (.empty)))) (.node ⟨2600,3800,163829⟩ (.node ⟨2600,3000,228195⟩ (.node ⟨2500,4000,134148⟩ (.node ⟨2500,3400,198185⟩ (.empty) (.empty)) (.empty)) (.node ⟨2600,3400,199490⟩ (.node ⟨2600,3200,214581⟩ (.empty) (.empty)) (.empty))) (.node ⟨2800,3000,223090⟩ (.node ⟨2800,2800,232497⟩ (.node ⟨2600,4000,142154⟩ (.empty) (.empty)) (.empty)) (.node ⟨2800,3200,212294⟩ (.empty) (.empty))))) (.node ⟨3200,5013,67232⟩ (.node ⟨3000,3800,175004⟩ (.node ⟨2800,4000,153668⟩ (.node ⟨2800,3800,171071⟩ (.node ⟨2800,3600,186428⟩ (.empty) (.empty)) (.empty)) (.node ⟨3000,3400,198506⟩ (.node ⟨3000,3000,216345⟩ (.empty) (.empty)) (.empty))) (.node ⟨3200,3400,195073⟩ (.node ⟨3200,3200,202331⟩ (.node ⟨3000,4000,160860⟩ (.empty) (.empty)) (.empty)) (.node ⟨3200,4000,164922⟩ (.empty) (.empty)))) (.node ⟨3400,5013,91483⟩ (.node ⟨3400,3800,175757⟩ (.node ⟨3400,3600,183586⟩ (.node ⟨3400,3400,190050⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,4000,166569⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3800,3800,169527⟩ (.node ⟨3600,5013,106552⟩ (.empty) (.empty)) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty)))))
set_option maxRecDepth 60000 in
theorem pieceT153_valid : tableOK pieceT153 = true := by decide +kernel
def pieceTree153 : FiniteTree := .split 6 3400 (.reversed 1 4) (.split 0 2200 (.split 7 3800 (.reversed 1 5) (.split 5 3400 (.split 6 3800 (.reversed 1 4) (.split 2 2800 (.split 4 3000 (.reversed 1 3) (.split 0 1600 (.split 4 3200 (.reversed 1 3) (.split 3 3000 (.split 7 4000 (.cycled 1 5) (.charged)) (.split 7 4000 (.cycled 1 5) (.charged)))) (.split 3 3000 (.reversed 0 4) (.split 2 2500 (.split 3 3200 (.reversed 0 4) (.split 0 1900 (.split 7 4000 (.cycled 1 5) (.charged)) (.reversed 0 4))) (.reversed 0 4))))) (.split 6 4000 (.cycled 1 4) (.charged)))) (.split 4 3400 (.split 2 2800 (.split 5 3800 (.split 0 1600 (.split 6 3800 (.split 4 3000 (.cycled 1 4) (.split 6 3600 (.reversed 1 4) (.charged))) (.charged)) (.split 6 3800 (.split 4 3000 (.reversed 0 3) (.split 6 3600 (.reversed 1 4) (.charged))) (.charged))) (.charged)) (.split 6 3800 (.split 1 2800 (.split 5 3600 (.reversed 1 4) (.charged)) (.reversed 1 4)) (.charged))) (.charged)))) (.split 6 3800 (.cycled 0 5) (.split 5 3400 (.reversed 0 4) (.charged))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree153_ok : check6 pieceT153 pieceB153 pieceTree153 = true := by decide +kernel
theorem pieceQ153 : NoBox pieceB153 := check6_sound pieceT153 pieceTree153 pieceT153_valid pieceB153 pieceTree153_ok
def pieceB154 : Box := ⟨fun i => (#[1000,1000,1000,3400,3400,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT154: TickTable := .node ⟨3400,5013,91483⟩ (.empty) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT154_valid : tableOK pieceT154 = true := by decide +kernel
def pieceTree154 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree154_ok : check6 pieceT154 pieceB154 pieceTree154 = true := by decide +kernel
theorem pieceQ154 : NoBox pieceB154 := check6_sound pieceT154 pieceTree154 pieceT154_valid pieceB154 pieceTree154_ok
#print axioms A023393M6.pieceQ154
end
end A023393M6