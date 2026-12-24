import GraphlessM6.Base
namespace A023393M6
noncomputable section
open A023393M5
def pieceB000 : Box := ⟨fun i => (#[1000,1000,1000,1000,1000,1000,1000,1000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2600,2600,2600,2600,2600,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT000: TickTable := .node ⟨2600,2600,251330⟩ (.node ⟨1000,2600,242725⟩ (.empty) (.empty)) (.empty)
set_option maxRecDepth 60000 in
theorem pieceT000_valid : tableOK pieceT000 = true := by decide +kernel
def pieceTree000 : FiniteTree := .reversed 0 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree000_ok : check6 pieceT000 pieceB000 pieceTree000 = true := by decide +kernel
theorem pieceQ000 : NoBox pieceB000 := check6_sound pieceT000 pieceTree000 pieceT000_valid pieceB000 pieceTree000_ok
def pieceB001 : Box := ⟨fun i => (#[1000,1000,1000,1000,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2600,2600,2600,2600,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT001: TickTable := .node ⟨2600,2600,251330⟩ (.node ⟨2200,2600,268711⟩ (.node ⟨1800,1800,374957⟩ (.node ⟨1000,2600,242725⟩ (.node ⟨1000,2200,362643⟩ (.node ⟨1000,1800,478562⟩ (.empty) (.empty)) (.empty)) (.node ⟨1400,2600,275455⟩ (.empty) (.empty))) (.node ⟨1800,3400,155957⟩ (.node ⟨1800,2600,278505⟩ (.empty) (.empty)) (.node ⟨2200,2200,300390⟩ (.empty) (.empty)))) (.node ⟨2400,2600,260806⟩ (.node ⟨2200,3500,176600⟩ (.node ⟨2200,3400,188979⟩ (.empty) (.empty)) (.node ⟨2200,3800,133073⟩ (.empty) (.empty))) (.node ⟨2400,3800,151984⟩ (.node ⟨2400,3200,214581⟩ (.empty) (.empty)) (.node ⟨2400,4000,124063⟩ (.empty) (.empty))))) (.node ⟨3200,5013,67232⟩ (.node ⟨2600,4000,142154⟩ (.node ⟨2600,3500,191328⟩ (.node ⟨2600,3400,199490⟩ (.node ⟨2600,3200,214581⟩ (.empty) (.empty)) (.empty)) (.node ⟨2600,3800,163829⟩ (.empty) (.empty))) (.node ⟨3200,3500,190922⟩ (.node ⟨3200,3200,202331⟩ (.empty) (.empty)) (.node ⟨3200,3800,176401⟩ (.empty) (.empty)))) (.node ⟨3500,3800,174775⟩ (.node ⟨3400,5013,91483⟩ (.node ⟨3400,3400,190050⟩ (.empty) (.empty)) (.node ⟨3500,3500,184460⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3500,5013,99803⟩ (.empty) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty)))))
set_option maxRecDepth 60000 in
theorem pieceT001_valid : tableOK pieceT001 = true := by decide +kernel
def pieceTree001 : FiniteTree := .split 0 1800 (.split 7 3400 (.split 2 1800 (.reversed 0 1) (.reversed 2 4)) (.split 2 1800 (.reversed 0 1) (.split 6 3400 (.split 0 1400 (.split 1 1800 (.split 1 1400 (.radial) (.reversed 0 2)) (.split 1 2200 (.reversed 0 2) (.reversed 1 3))) (.reversed 0 2)) (.split 0 1400 (.split 5 3400 (.split 2 2200 (.reversed 0 2) (.split 1 1800 (.split 1 1400 (.radial) (.reversed 0 2)) (.split 1 2200 (.reversed 0 2) (.reversed 1 3)))) (.split 5 3800 (.split 1 1800 (.split 1 1400 (.radial) (.reversed 0 2)) (.split 6 3800 (.split 4 3200 (.split 1 2200 (.reversed 0 2) (.split 7 3800 (.reversed 1 5) (.split 1 2400 (.reversed 0 2) (.reversed 1 4)))) (.split 1 2200 (.reversed 0 2) (.split 7 3800 (.split 4 3500 (.cycled 1 5) (.charged)) (.split 4 3500 (.split 7 4000 (.split 1 2400 (.reversed 0 2) (.reversed 1 5)) (.charged)) (.charged))))) (.charged))) (.charged))) (.reversed 0 2))))) (.reversed 0 2)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree001_ok : check6 pieceT001 pieceB001 pieceTree001 = true := by decide +kernel
theorem pieceQ001 : NoBox pieceB001 := check6_sound pieceT001 pieceTree001 pieceT001_valid pieceB001 pieceTree001_ok
def pieceB002 : Box := ⟨fun i => (#[1000,1000,1000,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT002: TickTable := .node ⟨1600,1600,429714⟩ (.node ⟨1000,2200,362643⟩ (.node ⟨1000,1600,543350⟩ (.empty) (.empty)) (.empty)) (.node ⟨1600,2200,339548⟩ (.empty) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT002_valid : tableOK pieceT002 = true := by decide +kernel
def pieceTree002 : FiniteTree := .reversed 0 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree002_ok : check6 pieceT002 pieceB002 pieceTree002 = true := by decide +kernel
theorem pieceQ002 : NoBox pieceB002 := check6_sound pieceT002 pieceTree002 pieceT002_valid pieceB002 pieceTree002_ok
def pieceB003 : Box := ⟨fun i => (#[1000,1600,1600,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,3400,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT003: TickTable := .node ⟨2600,3400,199490⟩ (.node ⟨2200,3400,188979⟩ (.node ⟨1600,3400,119678⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,3400,190050⟩ (.empty) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT003_valid : tableOK pieceT003 = true := by decide +kernel
def pieceTree003 : FiniteTree := .reversed 1 5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree003_ok : check6 pieceT003 pieceB003 pieceTree003 = true := by decide +kernel
theorem pieceQ003 : NoBox pieceB003 := check6_sound pieceT003 pieceTree003 pieceT003_valid pieceB003 pieceTree003_ok
def pieceB004 : Box := ⟨fun i => (#[1000,1600,1600,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1900,1900,1900,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT004: TickTable := .node ⟨1600,1900,383793⟩ (.node ⟨1000,1900,448559⟩ (.empty) (.empty)) (.node ⟨1900,1900,352834⟩ (.empty) (.empty))
set_option maxRecDepth 60000 in
theorem pieceT004_valid : tableOK pieceT004 = true := by decide +kernel
def pieceTree004 : FiniteTree := .reversed 0 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree004_ok : check6 pieceT004 pieceB004 pieceTree004 = true := by decide +kernel
theorem pieceQ004 : NoBox pieceB004 := check6_sound pieceT004 pieceTree004 pieceT004_valid pieceB004 pieceTree004_ok
def pieceB005 : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,3400,3400,3400,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT005: TickTable := .node ⟨1900,1900,352834⟩ (.node ⟨1600,1900,383793⟩ (.node ⟨1450,2200,347398⟩ (.node ⟨1000,2200,362643⟩ (.empty) (.empty)) (.empty)) (.node ⟨1675,3400,136031⟩ (.node ⟨1675,2200,335279⟩ (.empty) (.empty)) (.empty))) (.node ⟨2600,3400,199490⟩ (.node ⟨2200,3400,188979⟩ (.node ⟨1900,3400,167601⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,3400,190050⟩ (.empty) (.empty)))
set_option maxRecDepth 60000 in
theorem pieceT005_valid : tableOK pieceT005 = true := by decide +kernel
def pieceTree005 : FiniteTree := .split 1 1900 (.split 0 1450 (.reversed 0 1) (.split 0 1675 (.reversed 0 1) (.reversed 0 5))) (.reversed 1 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree005_ok : check6 pieceT005 pieceB005 pieceTree005 = true := by decide +kernel
theorem pieceQ005 : NoBox pieceB005 := check6_sound pieceT005 pieceTree005 pieceT005_valid pieceB005 pieceTree005_ok
def pieceB006 : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1900,1900,2200,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT006: TickTable := .node ⟨1900,3400,167601⟩ (.node ⟨1775,2200,329276⟩ (.node ⟨1675,1900,376058⟩ (.node ⟨1450,3000,195976⟩ (.node ⟨1450,2200,347398⟩ (.node ⟨1000,2200,362643⟩ (.empty) (.empty)) (.empty)) (.node ⟨1600,2200,339548⟩ (.node ⟨1600,1900,383793⟩ (.empty) (.empty)) (.empty))) (.node ⟨1675,3200,180307⟩ (.node ⟨1675,2200,335279⟩ (.node ⟨1675,2050,355657⟩ (.empty) (.empty)) (.empty)) (.node ⟨1675,3300,159516⟩ (.empty) (.empty)))) (.node ⟨1900,2050,337198⟩ (.node ⟨1775,3600,103477⟩ (.node ⟨1775,3400,152525⟩ (.node ⟨1775,3300,172278⟩ (.empty) (.empty)) (.empty)) (.node ⟨1900,1900,352834⟩ (.empty) (.empty))) (.node ⟨1900,3200,199448⟩ (.node ⟨1900,3000,227508⟩ (.node ⟨1900,2200,321319⟩ (.empty) (.empty)) (.empty)) (.node ⟨1900,3300,184119⟩ (.empty) (.empty))))) (.node ⟨3200,3700,181590⟩ (.node ⟨2200,3400,188979⟩ (.node ⟨2050,3400,180315⟩ (.node ⟨2050,3300,194058⟩ (.node ⟨1900,3600,129110⟩ (.empty) (.empty)) (.empty)) (.node ⟨2200,3300,200629⟩ (.node ⟨2050,3700,131566⟩ (.empty) (.empty)) (.empty))) (.node ⟨3200,3400,195073⟩ (.node ⟨2200,3700,148944⟩ (.node ⟨2200,3600,163333⟩ (.empty) (.empty)) (.empty)) (.node ⟨3200,3600,186428⟩ (.empty) (.empty)))) (.node ⟨3400,3700,179840⟩ (.node ⟨3400,3400,190050⟩ (.node ⟨3300,5013,81005⟩ (.node ⟨3200,5013,67232⟩ (.empty) (.empty)) (.empty)) (.node ⟨3400,3600,183586⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3700,5013,112080⟩ (.node ⟨3600,5013,106552⟩ (.empty) (.empty)) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty)))))
set_option maxRecDepth 60000 in
theorem pieceT006_valid : tableOK pieceT006 = true := by decide +kernel
def pieceTree006 : FiniteTree := .split 0 1450 (.reversed 0 1) (.split 7 3800 (.split 3 3000 (.reversed 0 2) (.split 0 1675 (.reversed 0 1) (.split 3 3200 (.reversed 0 2) (.split 7 3600 (.reversed 2 4) (.split 2 2050 (.reversed 0 1) (.split 6 3600 (.split 0 1775 (.reversed 0 1) (.reversed 0 5)) (.split 0 1775 (.reversed 0 1) (.split 7 3700 (.reversed 2 4) (.split 3 3300 (.cycled 0 4) (.charged)))))))))) (.split 3 3000 (.reversed 0 2) (.split 6 3800 (.split 0 1675 (.reversed 0 1) (.split 7 4000 (.split 3 3200 (.reversed 0 2) (.split 6 3600 (.split 0 1775 (.reversed 0 1) (.reversed 0 5)) (.split 5 3300 (.reversed 0 4) (.charged)))) (.split 3 3200 (.reversed 0 2) (.split 6 3600 (.split 0 1775 (.reversed 0 1) (.reversed 0 5)) (.split 5 3300 (.reversed 0 4) (.charged)))))) (.split 0 1675 (.reversed 0 1) (.split 7 4000 (.split 3 3200 (.reversed 0 2) (.split 2 2050 (.reversed 0 1) (.split 5 3300 (.reversed 0 4) (.charged)))) (.split 3 3200 (.reversed 0 2) (.charged)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree006_ok : check6 pieceT006 pieceB006 pieceTree006 = true := by decide +kernel
theorem pieceQ006 : NoBox pieceB006 := check6_sound pieceT006 pieceTree006 pieceT006_valid pieceB006 pieceTree006_ok
def pieceB007 : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1900,1900,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
def pieceT007: TickTable := .node ⟨1900,2200,321319⟩ (.node ⟨1675,2200,335279⟩ (.node ⟨1600,2200,339548⟩ (.node ⟨1450,3000,195976⟩ (.node ⟨1450,2200,347398⟩ (.node ⟨1000,2200,362643⟩ (.empty) (.empty)) (.empty)) (.node ⟨1600,1900,383793⟩ (.empty) (.empty))) (.node ⟨1675,1900,376058⟩ (.node ⟨1675,1775,393247⟩ (.empty) (.empty)) (.node ⟨1675,2050,355657⟩ (.empty) (.empty)))) (.node ⟨1775,2200,329276⟩ (.node ⟨1675,3300,159516⟩ (.node ⟨1675,3200,180307⟩ (.empty) (.empty)) (.node ⟨1775,1775,380963⟩ (.empty) (.empty))) (.node ⟨1900,1900,352834⟩ (.node ⟨1775,3300,172278⟩ (.empty) (.empty)) (.node ⟨1900,2050,337198⟩ (.empty) (.empty))))) (.node ⟨3200,5013,67232⟩ (.node ⟨2050,3600,149464⟩ (.node ⟨1900,3300,184119⟩ (.node ⟨1900,3200,199448⟩ (.node ⟨1900,3000,227508⟩ (.empty) (.empty)) (.empty)) (.node ⟨2050,3300,194058⟩ (.empty) (.empty))) (.node ⟨2200,3600,163333⟩ (.node ⟨2200,3300,200629⟩ (.empty) (.empty)) (.node ⟨3200,3600,186428⟩ (.empty) (.empty)))) (.node ⟨3600,3600,179194⟩ (.node ⟨3400,3600,183586⟩ (.node ⟨3300,5013,81005⟩ (.empty) (.empty)) (.node ⟨3400,5013,91483⟩ (.empty) (.empty))) (.node ⟨3800,5013,116621⟩ (.node ⟨3600,5013,106552⟩ (.empty) (.empty)) (.node ⟨4000,5013,123352⟩ (.empty) (.empty)))))
set_option maxRecDepth 60000 in
theorem pieceT007_valid : tableOK pieceT007 = true := by decide +kernel
def pieceTree007 : FiniteTree := .split 0 1450 (.reversed 0 1) (.split 4 3400 (.split 5 3800 (.split 7 3800 (.split 3 3000 (.reversed 0 2) (.split 0 1675 (.reversed 0 1) (.split 3 3200 (.reversed 0 2) (.split 7 3600 (.split 2 2050 (.reversed 0 1) (.reversed 2 4)) (.split 5 3600 (.split 6 3600 (.split 2 2050 (.reversed 0 1) (.split 1 1775 (.reversed 0 1) (.split 4 3300 (.cycled 0 3) (.charged)))) (.charged)) (.charged)))))) (.split 6 3800 (.split 4 3000 (.reversed 0 2) (.split 3 3000 (.reversed 0 2) (.split 0 1675 (.reversed 0 1) (.split 3 3200 (.reversed 0 2) (.split 7 4000 (.split 5 3600 (.split 6 3600 (.split 2 2050 (.reversed 0 1) (.split 1 1775 (.reversed 0 1) (.split 4 3300 (.cycled 0 3) (.charged)))) (.charged)) (.charged)) (.charged)))))) (.charged))) (.charged)) (.split 4 3800 (.split 7 3800 (.split 3 3000 (.reversed 0 2) (.split 0 1675 (.reversed 0 1) (.split 3 3200 (.reversed 0 2) (.split 7 3600 (.split 2 2050 (.reversed 0 1) (.reversed 2 4)) (.charged))))) (.charged)) (.charged)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree007_ok : check6 pieceT007 pieceB007 pieceTree007 = true := by decide +kernel
theorem pieceQ007 : NoBox pieceB007 := check6_sound pieceT007 pieceTree007 pieceT007_valid pieceB007 pieceTree007_ok
#print axioms A023393M6.pieceQ007
end
end A023393M6