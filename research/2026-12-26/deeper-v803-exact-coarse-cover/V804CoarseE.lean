import V804CoarseInventory
import V802CoarseA
import V802CoarseB
import V802CoarseC
import V802CoarseD
import V802CoarseE
import V802CoarseF
namespace A023393CoarseInventory
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseTable

def route144 : Route := (.fixed witness70)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK144 : verified residuals (phaseAt 0) (rawAt 4) route144=true := by decide +kernel

def route145 : Route := (.fixed witness71)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK145 : verified residuals (phaseAt 1) (rawAt 4) route145=true := by decide +kernel

def route146 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness172)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness214)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 19)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK146 : verified residuals (phaseAt 2) (rawAt 4) route146=true := by decide +kernel

def route147 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness173)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness215)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 20)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK147 : verified residuals (phaseAt 3) (rawAt 4) route147=true := by decide +kernel

def route148 : Route := (.fixed witness72)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK148 : verified residuals (phaseAt 4) (rawAt 4) route148=true := by decide +kernel

def route149 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness174)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness186))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK149 : verified residuals (phaseAt 5) (rawAt 4) route149=true := by decide +kernel

def route150 : Route := (.fixed witness73)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK150 : verified residuals (phaseAt 6) (rawAt 4) route150=true := by decide +kernel

def route151 : Route := (.fixed witness74)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK151 : verified residuals (phaseAt 7) (rawAt 4) route151=true := by decide +kernel

def route152 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness175)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness216)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 21)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK152 : verified residuals (phaseAt 8) (rawAt 4) route152=true := by decide +kernel

def route153 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness176)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness217)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 22)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK153 : verified residuals (phaseAt 9) (rawAt 4) route153=true := by decide +kernel

def route154 : Route := (.fixed witness75)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK154 : verified residuals (phaseAt 10) (rawAt 4) route154=true := by decide +kernel

def route155 : Route := (.fixed witness76)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK155 : verified residuals (phaseAt 11) (rawAt 4) route155=true := by decide +kernel

def route156 : Route := (.fixed witness77)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK156 : verified residuals (phaseAt 12) (rawAt 4) route156=true := by decide +kernel

def route157 : Route := (.fixed witness78)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK157 : verified residuals (phaseAt 13) (rawAt 4) route157=true := by decide +kernel

def route158 : Route := (.fixed witness79)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK158 : verified residuals (phaseAt 14) (rawAt 4) route158=true := by decide +kernel

def route159 : Route := (.fixed witness80)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK159 : verified residuals (phaseAt 15) (rawAt 4) route159=true := by decide +kernel

def route160 : Route := (.fixed witness81)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK160 : verified residuals (phaseAt 16) (rawAt 4) route160=true := by decide +kernel

def route161 : Route := (.fixed witness82)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK161 : verified residuals (phaseAt 17) (rawAt 4) route161=true := by decide +kernel

def route162 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness177)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness218)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 23)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK162 : verified residuals (phaseAt 18) (rawAt 4) route162=true := by decide +kernel

def route163 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness178)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness219)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 24)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK163 : verified residuals (phaseAt 19) (rawAt 4) route163=true := by decide +kernel

def route164 : Route := (.fixed witness83)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK164 : verified residuals (phaseAt 20) (rawAt 4) route164=true := by decide +kernel

def route165 : Route := (.fixed witness84)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK165 : verified residuals (phaseAt 21) (rawAt 4) route165=true := by decide +kernel

def route166 : Route := (.fixed witness85)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK166 : verified residuals (phaseAt 22) (rawAt 4) route166=true := by decide +kernel

def route167 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness179)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness220)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness227)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK167 : verified residuals (phaseAt 23) (rawAt 4) route167=true := by decide +kernel

def route168 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness180)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness221)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 25)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK168 : verified residuals (phaseAt 24) (rawAt 4) route168=true := by decide +kernel

def route169 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness181)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness222)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 26)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK169 : verified residuals (phaseAt 25) (rawAt 4) route169=true := by decide +kernel

def route170 : Route := (.fixed witness86)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK170 : verified residuals (phaseAt 26) (rawAt 4) route170=true := by decide +kernel

def route171 : Route := (.fixed witness87)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK171 : verified residuals (phaseAt 27) (rawAt 4) route171=true := by decide +kernel

def route172 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness182)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness223)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 27)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK172 : verified residuals (phaseAt 28) (rawAt 4) route172=true := by decide +kernel

def route173 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness183)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness224)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 28)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK173 : verified residuals (phaseAt 29) (rawAt 4) route173=true := by decide +kernel

def route174 : Route := (.fixed witness88)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK174 : verified residuals (phaseAt 30) (rawAt 4) route174=true := by decide +kernel

def route175 : Route := (.fixed witness89)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK175 : verified residuals (phaseAt 31) (rawAt 4) route175=true := by decide +kernel

def route176 : Route := (.fixed witness90)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK176 : verified residuals (phaseAt 32) (rawAt 4) route176=true := by decide +kernel

def route177 : Route := (.fixed witness91)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK177 : verified residuals (phaseAt 33) (rawAt 4) route177=true := by decide +kernel

def route178 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness184)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness225)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 29)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK178 : verified residuals (phaseAt 34) (rawAt 4) route178=true := by decide +kernel

def route179 : Route := (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness185)) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness226)) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 30)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK179 : verified residuals (phaseAt 35) (rawAt 4) route179=true := by decide +kernel

theorem cover4 {m θ : Nat→ℝ} (H : Handler m θ) (q : Fin 36)
    (P : Pose (rawAt 4) (phaseAt q) m θ) : False := by
  fin_cases q
  · exact verified_exhausts_or_routes H P routeOK144
  · exact verified_exhausts_or_routes H P routeOK145
  · exact verified_exhausts_or_routes H P routeOK146
  · exact verified_exhausts_or_routes H P routeOK147
  · exact verified_exhausts_or_routes H P routeOK148
  · exact verified_exhausts_or_routes H P routeOK149
  · exact verified_exhausts_or_routes H P routeOK150
  · exact verified_exhausts_or_routes H P routeOK151
  · exact verified_exhausts_or_routes H P routeOK152
  · exact verified_exhausts_or_routes H P routeOK153
  · exact verified_exhausts_or_routes H P routeOK154
  · exact verified_exhausts_or_routes H P routeOK155
  · exact verified_exhausts_or_routes H P routeOK156
  · exact verified_exhausts_or_routes H P routeOK157
  · exact verified_exhausts_or_routes H P routeOK158
  · exact verified_exhausts_or_routes H P routeOK159
  · exact verified_exhausts_or_routes H P routeOK160
  · exact verified_exhausts_or_routes H P routeOK161
  · exact verified_exhausts_or_routes H P routeOK162
  · exact verified_exhausts_or_routes H P routeOK163
  · exact verified_exhausts_or_routes H P routeOK164
  · exact verified_exhausts_or_routes H P routeOK165
  · exact verified_exhausts_or_routes H P routeOK166
  · exact verified_exhausts_or_routes H P routeOK167
  · exact verified_exhausts_or_routes H P routeOK168
  · exact verified_exhausts_or_routes H P routeOK169
  · exact verified_exhausts_or_routes H P routeOK170
  · exact verified_exhausts_or_routes H P routeOK171
  · exact verified_exhausts_or_routes H P routeOK172
  · exact verified_exhausts_or_routes H P routeOK173
  · exact verified_exhausts_or_routes H P routeOK174
  · exact verified_exhausts_or_routes H P routeOK175
  · exact verified_exhausts_or_routes H P routeOK176
  · exact verified_exhausts_or_routes H P routeOK177
  · exact verified_exhausts_or_routes H P routeOK178
  · exact verified_exhausts_or_routes H P routeOK179
end A023393CoarseInventory
#print axioms A023393CoarseInventory.cover4
