import GraphlessM6.Base
namespace A023393M6
noncomputable section
open A023393M5
def pieceB144 : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3600,3600,3600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT144: TickTable := .node ⟨3600,5013,106552⟩ (.empty) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT144_valid : tableOK pieceT144 = true := by decide +kernel
def pieceTree144 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree144_ok : check6 pieceT144 pieceB144 pieceTree144 = true := by decide +kernel
theorem pieceQ144 : NoBox pieceB144 := check6_sound pieceT144 pieceTree144 pieceT144_valid pieceB144 pieceTree144_ok
def pieceB145 : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3400,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3800,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT145: TickTable := .node ⟨3800,5013,116621⟩ (.node ⟨3400,5013,91483⟩ (.empty) (.empty)) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT145_valid : tableOK pieceT145 = true := by decide +kernel
def pieceTree145 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree145_ok : check6 pieceT145 pieceB145 pieceTree145 = true := by decide +kernel
theorem pieceQ145 : NoBox pieceB145 := check6_sound pieceT145 pieceTree145 pieceT145_valid pieceB145 pieceTree145_ok
def pieceB146 : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3500,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT146: TickTable := .node ⟨2800,4000,153668⟩ (.node ⟨2500,3600,179599⟩ (.node ⟨1600,1600,429714⟩ (.node ⟨1300,1600,480650⟩ (.node ⟨1000,2500,274765⟩ (.node ⟨1000,1600,543350⟩ (.empty) (.empty)) (.empty)) (.node ⟨1300,2500,292706⟩ (.empty) (.empty))) (.node ⟨2200,3700,148944⟩ (.node ⟨2200,3600,163333⟩ (.node ⟨1600,2500,294664⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,3800,133073⟩ (.empty) (.empty)))) (.node ⟨2600,4000,142154⟩ (.node ⟨2600,3700,173562⟩ (.node ⟨2600,3600,182704⟩ (.node ⟨2500,4000,134148⟩ (.empty) (.empty)) (.empty)) (.node ⟨2600,3800,163829⟩ (.empty) (.empty))) (.node ⟨2800,3700,178977⟩ (.node ⟨2800,3600,186428⟩ (.empty) (.empty)) (.node ⟨2800,3800,171071⟩ (.empty) (.empty))))) (.node ⟨3400,3800,175757⟩ (.node ⟨3200,3700,181590⟩ (.node ⟨3000,4000,160860⟩ (.node ⟨3000,3700,181440⟩ (.node ⟨3000,3600,187492⟩ (.empty) (.empty)) (.empty)) (.node ⟨3200,3600,186428⟩ (.empty) (.empty))) (.node ⟨3400,3600,183586⟩ (.node ⟨3200,5013,67232⟩ (.empty) (.empty)) (.node ⟨3400,3700,179840⟩ (.empty) (.empty)))) (.node ⟨3600,5013,106552⟩ (.node ⟨3500,3600,181573⟩ (.node ⟨3400,5013,91483⟩ (.node ⟨3400,4000,166569⟩ (.empty) (.empty)) (.empty)) (.node ⟨3500,3700,178342⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3700,5013,112080⟩ (.empty) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty)))))
set_option maxRecDepth 60000 in
theorem pieceT146_valid : tableOK pieceT146 = true := by decide +kernel
def pieceTree146 : FiniteTree := .split 1 1300 (.radial) (.split 7 3800 (.split 6 3600 (.cycled 2 4) (.split 3 3000 (.split 7 3700 (.reversed 2 4) (.charged)) (.split 7 3700 (.reversed 2 4) (.charged)))) (.split 7 4000 (.split 3 3000 (.split 5 3600 (.split 2 2500 (.split 0 1300 (.cycled 0 1) (.reversed 0 1)) (.split 6 3600 (.cycled 2 4) (.charged))) (.charged)) (.split 5 3600 (.split 2 2500 (.split 0 1300 (.cycled 0 1) (.reversed 0 1)) (.split 6 3600 (.cycled 2 4) (.charged))) (.charged))) (.charged)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree146_ok : check6 pieceT146 pieceB146 pieceTree146 = true := by decide +kernel
theorem pieceQ146 : NoBox pieceB146 := check6_sound pieceT146 pieceTree146 pieceT146_valid pieceB146 pieceTree146_ok
def pieceB147 : Box := ⟨fun i => (#[1000,1600,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3500,3600,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT147: TickTable := .node ⟨2600,3700,173562⟩ (.node ⟨2200,2800,251149⟩ (.node ⟨1750,2500,292310⟩ (.node ⟨1600,2350,317322⟩ (.node ⟨1600,1750,406376⟩ (.node ⟨1000,2350,319660⟩ (.node ⟨1000,1900,448559⟩ (.empty) (.empty)) (.empty)) (.node ⟨1600,1900,383793⟩ (.empty) (.empty))) (.node ⟨1750,1750,387181⟩ (.node ⟨1600,3000,211374⟩ (.node ⟨1600,2500,294664⟩ (.empty) (.empty)) (.empty)) (.node ⟨1750,2350,311773⟩ (.empty) (.empty)))) (.node ⟨1900,2800,253097⟩ (.node ⟨1900,2350,305093⟩ (.node ⟨1750,3500,125339⟩ (.node ⟨1750,3000,221322⟩ (.empty) (.empty)) (.empty)) (.node ⟨1900,2500,288407⟩ (.empty) (.empty))) (.node ⟨1900,3600,129110⟩ (.node ⟨1900,3500,149491⟩ (.node ⟨1900,3000,227508⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,2500,277043⟩ (.empty) (.empty))))) (.node ⟨2350,4000,118019⟩ (.node ⟨2200,3700,148944⟩ (.node ⟨2200,3500,176600⟩ (.node ⟨2200,3350,194887⟩ (.node ⟨2200,3000,232231⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,3600,163333⟩ (.empty) (.empty))) (.node ⟨2350,3500,184170⟩ (.node ⟨2350,3350,199757⟩ (.node ⟨2200,3800,133073⟩ (.empty) (.empty)) (.empty)) (.node ⟨2350,3600,172978⟩ (.empty) (.empty)))) (.node ⟨2500,3800,158596⟩ (.node ⟨2500,3600,179599⟩ (.node ⟨2500,3500,189153⟩ (.node ⟨2500,3350,202524⟩ (.empty) (.empty)) (.empty)) (.node ⟨2500,3700,169448⟩ (.empty) (.empty))) (.node ⟨2600,3500,191328⟩ (.node ⟨2600,3350,203411⟩ (.node ⟨2500,4000,134148⟩ (.empty) (.empty)) (.empty)) (.node ⟨2600,3600,182704⟩ (.empty) (.empty)))))) (.node ⟨3200,4000,164922⟩ (.node ⟨3000,3700,181440⟩ (.node ⟨2800,3800,171071⟩ (.node ⟨2800,3000,223090⟩ (.node ⟨2600,4000,142154⟩ (.node ⟨2600,3800,163829⟩ (.empty) (.empty)) (.empty)) (.node ⟨2800,3600,186428⟩ (.empty) (.empty))) (.node ⟨3000,3500,193176⟩ (.node ⟨3000,3350,201040⟩ (.node ⟨2800,4000,153668⟩ (.empty) (.empty)) (.empty)) (.node ⟨3000,3600,187492⟩ (.empty) (.empty)))) (.node ⟨3175,4000,164558⟩ (.node ⟨3175,3350,197611⟩ (.node ⟨3000,4000,160860⟩ (.node ⟨3000,3800,175004⟩ (.empty) (.empty)) (.empty)) (.node ⟨3175,3500,191300⟩ (.empty) (.empty))) (.node ⟨3200,3600,186428⟩ (.node ⟨3200,3500,190922⟩ (.node ⟨3175,5013,63014⟩ (.empty) (.empty)) (.empty)) (.node ⟨3200,3700,181590⟩ (.empty) (.empty))))) (.node ⟨3400,5013,91483⟩ (.node ⟨3350,5013,86565⟩ (.node ⟨3350,3500,188120⟩ (.node ⟨3350,3350,192976⟩ (.node ⟨3200,5013,67232⟩ (.empty) (.empty)) (.empty)) (.node ⟨3350,4000,166356⟩ (.empty) (.empty))) (.node ⟨3400,3800,175757⟩ (.node ⟨3400,3600,183586⟩ (.node ⟨3400,3500,186992⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,4000,166569⟩ (.empty) (.empty)))) (.node ⟨3600,5013,106552⟩ (.node ⟨3500,3700,178342⟩ (.node ⟨3500,3600,181573⟩ (.node ⟨3500,3500,184460⟩ (.empty) (.empty)) (.empty)) (.node ⟨3500,5013,99803⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3700,5013,112080⟩ (.empty) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty))))))
set_option maxRecDepth 60000 in
theorem pieceT147_valid : tableOK pieceT147 = true := by decide +kernel
def pieceTree147 : FiniteTree := .split 0 1600 (.split 7 3800 (.split 3 3000 (.split 6 3600 (.cycled 2 4) (.split 2 2500 (.split 7 3700 (.reversed 2 4) (.charged)) (.reversed 2 4))) (.split 6 3600 (.cycled 2 4) (.split 2 2500 (.split 6 3700 (.cycled 2 4) (.charged)) (.reversed 2 4)))) (.split 3 3000 (.split 7 4000 (.split 2 2500 (.split 6 3600 (.split 1 1900 (.split 2 2350 (.cycled 0 1) (.split 0 1300 (.split 6 3500 (.cycled 2 4) (.charged)) (.split 6 3500 (.cycled 2 4) (.charged)))) (.split 4 3350 (.cycled 1 4) (.charged))) (.charged)) (.split 6 3600 (.cycled 2 4) (.charged))) (.charged)) (.split 7 4000 (.split 2 2500 (.split 6 3600 (.split 1 1900 (.split 2 2350 (.cycled 0 1) (.split 0 1300 (.split 3 3200 (.cycled 2 4) (.cycled 2 4)) (.split 3 3200 (.cycled 2 4) (.cycled 2 4)))) (.split 6 3500 (.reversed 1 4) (.charged))) (.charged)) (.split 6 3600 (.cycled 2 4) (.charged))) (.charged)))) (.split 7 3800 (.split 3 3000 (.split 6 3600 (.cycled 2 4) (.split 2 2500 (.split 7 3700 (.reversed 2 4) (.charged)) (.reversed 2 4))) (.split 6 3600 (.cycled 2 4) (.split 2 2500 (.split 6 3700 (.cycled 2 4) (.charged)) (.reversed 2 4)))) (.split 3 3000 (.split 0 1900 (.split 2 2500 (.split 1 1900 (.split 7 4000 (.split 0 1750 (.cycled 0 2) (.reversed 0 2)) (.charged)) (.cycled 0 2)) (.split 7 4000 (.split 1 1900 (.split 6 3600 (.cycled 2 4) (.charged)) (.split 6 3600 (.reversed 1 4) (.charged))) (.charged))) (.cycled 0 3)) (.split 7 4000 (.split 2 2500 (.split 6 3600 (.split 1 1900 (.split 4 3350 (.split 3 3175 (.split 6 3500 (.split 2 2350 (.split 1 1750 (.reversed 0 1) (.cycled 1 4)) (.cycled 2 4)) (.charged)) (.split 6 3500 (.split 2 2350 (.split 1 1750 (.reversed 0 1) (.cycled 1 4)) (.cycled 2 4)) (.charged))) (.charged)) (.split 6 3500 (.reversed 1 4) (.charged))) (.charged)) (.split 6 3600 (.cycled 2 4) (.charged))) (.charged))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree147_ok : check6 pieceT147 pieceB147 pieceTree147 = true := by decide +kernel
theorem pieceQ147 : NoBox pieceB147 := check6_sound pieceT147 pieceTree147 pieceT147_valid pieceB147 pieceTree147_ok
def pieceB148 : Box := ⟨fun i => (#[1000,1600,2200,2600,3200,3600,3600,3600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3500,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT148: TickTable := .node ⟨3600,5013,106552⟩ (.node ⟨3200,5013,67232⟩ (.empty) (.empty)) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT148_valid : tableOK pieceT148 = true := by decide +kernel
def pieceTree148 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree148_ok : check6 pieceT148 pieceB148 pieceTree148 = true := by decide +kernel
theorem pieceQ148 : NoBox pieceB148 := check6_sound pieceT148 pieceTree148 pieceT148_valid pieceB148 pieceTree148_ok
def pieceB149 : Box := ⟨fun i => (#[1000,1000,2200,2600,3500,3500,3500,3500,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3800,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT149: TickTable := .node ⟨3500,5013,99803⟩ (.empty) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT149_valid : tableOK pieceT149 = true := by decide +kernel
def pieceTree149 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree149_ok : check6 pieceT149 pieceB149 pieceTree149 = true := by decide +kernel
theorem pieceQ149 : NoBox pieceB149 := check6_sound pieceT149 pieceTree149 pieceT149_valid pieceB149 pieceTree149_ok
def pieceB150 : Box := ⟨fun i => (#[1000,1000,2800,2800,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3800,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT150: TickTable := .node ⟨3400,4000,166569⟩ (.node ⟨3200,3600,186428⟩ (.node ⟨3100,3800,175984⟩ (.node ⟨2800,4000,153668⟩ (.node ⟨2800,3800,171071⟩ (.empty) (.empty)) (.empty)) (.node ⟨3100,4000,163230⟩ (.empty) (.empty))) (.node ⟨3200,5013,67232⟩ (.node ⟨3200,3800,176401⟩ (.empty) (.empty)) (.node ⟨3400,3800,175757⟩ (.empty) (.empty)))) (.node ⟨3600,5013,106552⟩ (.node ⟨3500,3800,174775⟩ (.node ⟨3500,3600,181573⟩ (.node ⟨3400,5013,91483⟩ (.empty) (.empty)) (.empty)) (.node ⟨3500,5013,99803⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3800,3800,169527⟩ (.empty) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty))))
set_option maxRecDepth 60000 in
theorem pieceT150_valid : tableOK pieceT150 = true := by decide +kernel
def pieceTree150 : FiniteTree := .split 7 3800 (.reversed 2 4) (.split 1 1600 (.split 1 1300 (.radial) (.split 4 3500 (.split 7 4000 (.split 3 3100 (.split 5 3600 (.reversed 2 4) (.charged)) (.reversed 2 4)) (.charged)) (.charged))) (.split 4 3500 (.split 0 1600 (.split 7 4000 (.split 3 3100 (.split 5 3600 (.reversed 2 4) (.charged)) (.reversed 2 4)) (.charged)) (.split 7 4000 (.split 3 3100 (.split 5 3600 (.reversed 2 4) (.charged)) (.reversed 2 4)) (.charged))) (.charged)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree150_ok : check6 pieceT150 pieceB150 pieceTree150 = true := by decide +kernel
theorem pieceQ150 : NoBox pieceB150 := check6_sound pieceT150 pieceTree150 pieceT150_valid pieceB150 pieceTree150_ok
def pieceB151 : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3800,3800,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT151: TickTable := .node ⟨3400,5013,91483⟩ (.node ⟨3200,5013,67232⟩ (.empty) (.empty)) (.node ⟨3800,5013,116621⟩ (.empty) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT151_valid : tableOK pieceT151 = true := by decide +kernel
def pieceTree151 : FiniteTree := .charged
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree151_ok : check6 pieceT151 pieceB151 pieceTree151 = true := by decide +kernel
theorem pieceQ151 : NoBox pieceB151 := check6_sound pieceT151 pieceTree151 pieceT151_valid pieceB151 pieceTree151_ok
#print axioms A023393M6.pieceQ151
end
end A023393M6