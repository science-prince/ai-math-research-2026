import GraphlessM6.Base
namespace A023393M6
noncomputable section
open A023393M5
def pieceB080 : Box := ⟨fun i => (#[1000,1300,2200,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2500,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT080: TickTable := .node ⟨1300,2500,292706⟩ (.node ⟨1000,2500,274765⟩ (.node ⟨1000,1600,543350⟩ (.empty) (.empty)) (.node ⟨1300,1600,480650⟩ (.empty) (.empty))) (.node ⟨1600,2500,294664⟩ (.node ⟨1600,1600,429714⟩ (.empty) (.empty)) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT080_valid : tableOK pieceT080 = true := by decide +kernel
def pieceTree080 : FiniteTree := .split 3 3000 (.split 0 1300 (.cycled 0 1) (.reversed 0 1)) (.split 0 1300 (.cycled 0 1) (.reversed 0 1))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree080_ok : check6 pieceT080 pieceB080 pieceTree080 = true := by decide +kernel
theorem pieceQ080 : NoBox pieceB080 := check6_sound pieceT080 pieceTree080 pieceT080_valid pieceB080 pieceTree080_ok
def pieceB081 : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1150,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT081: TickTable := .empty
set_option maxRecDepth 60000 in
theorem pieceT081_valid : tableOK pieceT081 = true := by decide +kernel
def pieceTree081 : FiniteTree := .radial
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree081_ok : check6 pieceT081 pieceB081 pieceTree081 = true := by decide +kernel
theorem pieceQ081 : NoBox pieceB081 := check6_sound pieceT081 pieceTree081 pieceT081_valid pieceB081 pieceTree081_ok
def pieceB082 : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3900,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT082: TickTable := .node ⟨2650,3400,199878⟩ (.node ⟨1450,2650,267625⟩ (.node ⟨1225,2650,254662⟩ (.node ⟨1150,2650,247389⟩ (.node ⟨1150,1600,509832⟩ (.empty) (.empty)) (.node ⟨1225,1600,494814⟩ (.empty) (.empty))) (.node ⟨1300,2650,260253⟩ (.node ⟨1300,1600,480650⟩ (.empty) (.empty)) (.empty))) (.node ⟨2500,4000,134148⟩ (.node ⟨2500,3900,146899⟩ (.node ⟨1600,2650,271267⟩ (.empty) (.empty)) (.empty)) (.node ⟨2600,4000,142154⟩ (.node ⟨2600,3200,214581⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3000,3900,168155⟩ (.node ⟨2800,4000,153668⟩ (.node ⟨2650,4000,145533⟩ (.node ⟨2650,3900,156144⟩ (.empty) (.empty)) (.node ⟨2800,3900,162657⟩ (.empty) (.empty))) (.node ⟨3000,3400,198506⟩ (.node ⟨3000,3200,208124⟩ (.empty) (.empty)) (.empty))) (.node ⟨3200,3900,170851⟩ (.node ⟨3200,3200,202331⟩ (.node ⟨3000,4000,160860⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,3900,171335⟩ (.node ⟨3400,3400,190050⟩ (.empty) (.empty)) (.empty))))
set_option maxRecDepth 60000 in
theorem pieceT082_valid : tableOK pieceT082 = true := by decide +kernel
def pieceTree082 : FiniteTree := .split 2 2650 (.split 5 3200 (.cycled 2 4) (.split 1 1450 (.radial) (.split 4 3200 (.split 0 1225 (.cycled 0 1) (.cycled 0 1)) (.split 0 1225 (.cycled 0 1) (.cycled 0 1))))) (.cycled 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree082_ok : check6 pieceT082 pieceB082 pieceTree082 = true := by decide +kernel
theorem pieceQ082 : NoBox pieceB082 := check6_sound pieceT082 pieceTree082 pieceT082_valid pieceB082 pieceTree082_ok
def pieceB083 : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1450,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT083: TickTable := .empty
set_option maxRecDepth 60000 in
theorem pieceT083_valid : tableOK pieceT083 = true := by decide +kernel
def pieceTree083 : FiniteTree := .radial
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree083_ok : check6 pieceT083 pieceB083 pieceTree083 = true := by decide +kernel
theorem pieceQ083 : NoBox pieceB083 := check6_sound pieceT083 pieceTree083 pieceT083_valid pieceB083 pieceTree083_ok
def pieceB084 : Box := ⟨fun i => (#[1150,1450,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3100,3100,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT084: TickTable := .node ⟨2600,2800,240438⟩ (.node ⟨1600,3100,191967⟩ (.node ⟨1450,3100,171769⟩ (.empty) (.empty)) (.node ⟨2500,3100,222658⟩ (.empty) (.empty))) (.node ⟨2800,3100,217864⟩ (.node ⟨2800,2800,232497⟩ (.empty) (.empty)) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT084_valid : tableOK pieceT084 = true := by decide +kernel
def pieceTree084 : FiniteTree := .reversed 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree084_ok : check6 pieceT084 pieceB084 pieceTree084 = true := by decide +kernel
theorem pieceQ084 : NoBox pieceB084 := check6_sound pieceT084 pieceTree084 pieceT084_valid pieceB084 pieceTree084_ok
def pieceB085 : Box := ⟨fun i => (#[1150,1450,2500,2600,3000,3100,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2650,2800,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT085: TickTable := .node ⟨1300,1600,480650⟩ (.node ⟨1225,1600,494814⟩ (.node ⟨1150,2650,247389⟩ (.node ⟨1150,1600,509832⟩ (.empty) (.empty)) (.empty)) (.node ⟨1225,2650,254662⟩ (.empty) (.empty))) (.node ⟨1450,2650,267625⟩ (.node ⟨1300,2650,260253⟩ (.empty) (.empty)) (.node ⟨1600,2650,271267⟩ (.empty) (.empty)))
set_option maxRecDepth 60000 in
theorem pieceT085_valid : tableOK pieceT085 = true := by decide +kernel
def pieceTree085 : FiniteTree := .split 0 1225 (.cycled 0 1) (.cycled 0 1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree085_ok : check6 pieceT085 pieceB085 pieceTree085 = true := by decide +kernel
theorem pieceQ085 : NoBox pieceB085 := check6_sound pieceT085 pieceTree085 pieceT085_valid pieceB085 pieceTree085_ok
def pieceB086 : Box := ⟨fun i => (#[1150,1450,2650,2650,3000,3100,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3200,3200,3900,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT086: TickTable := .node ⟨2800,4100,144009⟩ (.node ⟨2650,4100,134009⟩ (.node ⟨2650,3900,156144⟩ (.node ⟨2650,3200,214205⟩ (.empty) (.empty)) (.empty)) (.node ⟨2800,3900,162657⟩ (.node ⟨2800,3200,212294⟩ (.empty) (.empty)) (.empty))) (.node ⟨3200,3200,202331⟩ (.node ⟨3000,3900,168155⟩ (.node ⟨3000,3200,208124⟩ (.empty) (.empty)) (.empty)) (.node ⟨3200,3900,170851⟩ (.empty) (.empty)))
set_option maxRecDepth 60000 in
theorem pieceT086_valid : tableOK pieceT086 = true := by decide +kernel
def pieceTree086 : FiniteTree := .cycled 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree086_ok : check6 pieceT086 pieceB086 pieceTree086 = true := by decide +kernel
theorem pieceQ086 : NoBox pieceB086 := check6_sound pieceT086 pieceTree086 pieceT086_valid pieceB086 pieceTree086_ok
def pieceB087 : Box := ⟨fun i => (#[1150,1450,2650,2650,3000,3100,3800,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT087: TickTable := .node ⟨2650,3200,214205⟩ (.node ⟨1525,2675,265508⟩ (.node ⟨1250,3150,100595⟩ (.node ⟨1225,3150,88198⟩ (.node ⟨1225,2675,248480⟩ (.node ⟨1175,2675,243398⟩ (.node ⟨1175,1600,504719⟩ (.empty) (.empty)) (.node ⟨1225,1600,494814⟩ (.empty) (.empty))) (.node ⟨1225,2725,235827⟩ (.node ⟨1225,2700,242205⟩ (.empty) (.empty)) (.node ⟨1225,3100,114294⟩ (.empty) (.empty)))) (.node ⟨1250,2675,250714⟩ (.node ⟨1225,3200,50733⟩ (.node ⟨1225,3175,71880⟩ (.empty) (.empty)) (.node ⟨1250,1600,490007⟩ (.empty) (.empty))) (.node ⟨1250,2750,232231⟩ (.node ⟨1250,2700,244649⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1300,3175,109582⟩ (.node ⟨1300,2725,243205⟩ (.node ⟨1275,3200,85759⟩ (.node ⟨1250,3200,70875⟩ (.empty) (.empty)) (.node ⟨1300,2675,254644⟩ (.empty) (.empty))) (.node ⟨1300,3100,139339⟩ (.node ⟨1300,2750,237361⟩ (.empty) (.empty)) (.node ⟨1300,3150,120248⟩ (.empty) (.empty)))) (.node ⟨1450,3100,171769⟩ (.node ⟨1450,2725,253385⟩ (.node ⟨1300,3200,97845⟩ (.empty) (.empty)) (.node ⟨1450,2800,238663⟩ (.empty) (.empty))) (.node ⟨1450,3200,144311⟩ (.node ⟨1450,3150,158550⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1600,2700,263241⟩ (.node ⟨1550,2675,266180⟩ (.node ⟨1525,3100,182961⟩ (.node ⟨1525,2750,252283⟩ (.node ⟨1525,2725,256735⟩ (.empty) (.empty)) (.node ⟨1525,2800,243235⟩ (.empty) (.empty))) (.node ⟨1525,3175,165354⟩ (.node ⟨1525,3150,171390⟩ (.empty) (.empty)) (.node ⟨1525,3200,159125⟩ (.empty) (.empty)))) (.node ⟨1550,3200,163328⟩ (.node ⟨1550,3150,175063⟩ (.node ⟨1550,2700,261930⟩ (.empty) (.empty)) (.node ⟨1550,3175,169281⟩ (.empty) (.empty))) (.node ⟨1600,2675,267270⟩ (.node ⟨1575,3200,167227⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1600,3200,170851⟩ (.node ⟨1600,3100,191967⟩ (.node ⟨1600,2750,255075⟩ (.node ⟨1600,2725,259176⟩ (.empty) (.empty)) (.node ⟨1600,2800,246750⟩ (.empty) (.empty))) (.node ⟨1600,3175,176325⟩ (.node ⟨1600,3150,181661⟩ (.empty) (.empty)) (.empty))) (.node ⟨2650,3100,220819⟩ (.node ⟨2650,2750,241263⟩ (.node ⟨2650,2725,242563⟩ (.empty) (.empty)) (.node ⟨2650,2800,238597⟩ (.empty) (.empty))) (.node ⟨2650,3175,215891⟩ (.node ⟨2650,3150,217556⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨2750,4216,128040⟩ (.node ⟨2725,2725,239210⟩ (.node ⟨2675,3175,215607⟩ (.node ⟨2650,4175,124623⟩ (.node ⟨2650,3850,161162⟩ (.node ⟨2650,3825,163605⟩ (.empty) (.empty)) (.node ⟨2650,4150,127832⟩ (.empty) (.empty))) (.node ⟨2650,4216,119164⟩ (.node ⟨2650,4200,121325⟩ (.empty) (.empty)) (.node ⟨2675,2725,241468⟩ (.empty) (.empty)))) (.node ⟨2675,4216,121575⟩ (.node ⟨2675,3825,164659⟩ (.node ⟨2675,3200,213966⟩ (.empty) (.empty)) (.node ⟨2675,4175,126838⟩ (.empty) (.empty))) (.node ⟨2700,4216,123852⟩ (.node ⟨2700,3200,213694⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2725,3850,164322⟩ (.node ⟨2725,3150,216474⟩ (.node ⟨2725,2800,235653⟩ (.node ⟨2725,2750,238046⟩ (.empty) (.empty)) (.node ⟨2725,3100,219472⟩ (.empty) (.empty))) (.node ⟨2725,3200,213390⟩ (.node ⟨2725,3175,214943⟩ (.empty) (.empty)) (.node ⟨2725,3825,166578⟩ (.empty) (.empty)))) (.node ⟨2725,4216,126004⟩ (.node ⟨2725,4175,130915⟩ (.node ⟨2725,4150,133815⟩ (.empty) (.empty)) (.node ⟨2725,4200,127945⟩ (.empty) (.empty))) (.node ⟨2750,4200,129916⟩ (.node ⟨2750,3200,213055⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3150,3200,203922⟩ (.node ⟨2800,4216,131792⟩ (.node ⟨2800,3200,212294⟩ (.node ⟨2800,3100,217864⟩ (.node ⟨2800,2800,232497⟩ (.empty) (.empty)) (.node ⟨2800,3150,215122⟩ (.empty) (.empty))) (.node ⟨2800,4150,138890⟩ (.node ⟨2800,3850,166931⟩ (.empty) (.empty)) (.node ⟨2800,4175,136250⟩ (.empty) (.empty)))) (.node ⟨3100,3825,174477⟩ (.node ⟨3000,3850,171633⟩ (.node ⟨3000,3200,208124⟩ (.empty) (.empty)) (.node ⟨3100,3200,205419⟩ (.empty) (.empty))) (.node ⟨3100,5013,47154⟩ (.node ⟨3100,3850,172946⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3200,3200,202331⟩ (.node ⟨3175,3200,203138⟩ (.node ⟨3150,3850,173379⟩ (.node ⟨3150,3825,174831⟩ (.empty) (.empty)) (.node ⟨3150,5013,58353⟩ (.empty) (.empty))) (.node ⟨3175,5013,63014⟩ (.node ⟨3175,3825,174956⟩ (.empty) (.empty)) (.empty))) (.node ⟨3850,5013,118575⟩ (.node ⟨3200,3850,173673⟩ (.node ⟨3200,3825,175048⟩ (.empty) (.empty)) (.node ⟨3825,5013,117623⟩ (.empty) (.empty))) (.node ⟨4175,5013,127195⟩ (.node ⟨4100,5013,125753⟩ (.empty) (.empty)) (.empty))))))
set_option maxRecDepth 60000 in
theorem pieceT087_valid : tableOK pieceT087 = true := by decide +kernel
def pieceTree087 : FiniteTree := .split 4 3100 (.split 1 1525 (.split 3 2725 (.split 0 1225 (.radial) (.cycled 0 3)) (.split 0 1225 (.radial) (.split 2 2725 (.cycled 0 4) (.split 6 3850 (.cycled 2 4) (.charged))))) (.cycled 1 3)) (.split 6 3850 (.split 3 2725 (.split 7 4150 (.cycled 2 4) (.split 1 1525 (.split 0 1225 (.radial) (.split 5 3150 (.cycled 0 4) (.split 0 1250 (.radial) (.split 4 3150 (.cycled 0 4) (.split 0 1275 (.radial) (.cycled 0 4)))))) (.split 5 3150 (.reversed 1 3) (.split 0 1225 (.split 0 1175 (.radial) (.split 4 3150 (.split 1 1550 (.radial) (.cycled 1 3)) (.split 1 1550 (.radial) (.split 3 2675 (.cycled 0 1) (.split 1 1575 (.radial) (.reversed 1 3)))))) (.split 4 3150 (.cycled 0 4) (.split 3 2675 (.reversed 0 2) (.split 7 4175 (.cycled 2 4) (.split 2 2675 (.reversed 0 2) (.split 0 1250 (.split 1 1550 (.radial) (.split 6 3825 (.split 5 3175 (.reversed 1 3) (.split 4 3175 (.cycled 1 3) (.split 3 2700 (.reversed 0 2) (.cycled 2 4)))) (.charged))) (.cycled 0 4)))))))))) (.split 7 4150 (.cycled 2 4) (.split 2 2725 (.split 7 4175 (.cycled 2 4) (.split 1 1525 (.split 0 1225 (.radial) (.split 5 3150 (.cycled 0 4) (.split 0 1250 (.radial) (.split 4 3150 (.cycled 0 4) (.split 0 1275 (.radial) (.cycled 0 4)))))) (.split 5 3150 (.reversed 1 3) (.split 0 1225 (.split 0 1175 (.radial) (.split 4 3150 (.split 1 1550 (.radial) (.cycled 1 3)) (.split 1 1550 (.radial) (.split 3 2750 (.split 2 2675 (.cycled 0 1) (.split 6 3825 (.cycled 2 4) (.charged))) (.split 6 3825 (.cycled 2 4) (.charged)))))) (.split 5 3175 (.cycled 0 4) (.split 4 3150 (.split 6 3825 (.split 3 2750 (.cycled 0 4) (.cycled 2 4)) (.charged)) (.split 6 3825 (.split 3 2750 (.split 7 4200 (.cycled 2 4) (.split 2 2675 (.split 0 1250 (.cycled 0 1) (.cycled 0 2)) (.cycled 2 4))) (.cycled 2 4)) (.charged)))))))) (.cycled 2 4)))) (.charged))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree087_ok : check6 pieceT087 pieceB087 pieceTree087 = true := by decide +kernel
theorem pieceQ087 : NoBox pieceB087 := check6_sound pieceT087 pieceTree087 pieceT087_valid pieceB087 pieceTree087_ok
#print axioms A023393M6.pieceQ087
end
end A023393M6