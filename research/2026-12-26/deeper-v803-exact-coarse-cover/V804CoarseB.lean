import V804CoarseInventory
import V802CoarseA
import V802CoarseB
import V802CoarseC
import V802CoarseD
import V802CoarseE
import V802CoarseF
namespace A023393CoarseInventory
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseTable

def route36 : Route := (.fixed witness0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK36 : verified residuals (phaseAt 0) (rawAt 1) route36=true := by decide +kernel

def route37 : Route := (.fixed witness1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK37 : verified residuals (phaseAt 1) (rawAt 1) route37=true := by decide +kernel

def route38 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness128))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK38 : verified residuals (phaseAt 2) (rawAt 1) route38=true := by decide +kernel

def route39 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness131)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness187)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 0)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK39 : verified residuals (phaseAt 3) (rawAt 1) route39=true := by decide +kernel

def route40 : Route := (.fixed witness2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK40 : verified residuals (phaseAt 4) (rawAt 1) route40=true := by decide +kernel

def route41 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness132)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness142))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK41 : verified residuals (phaseAt 5) (rawAt 1) route41=true := by decide +kernel

def route42 : Route := (.fixed witness3)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK42 : verified residuals (phaseAt 6) (rawAt 1) route42=true := by decide +kernel

def route43 : Route := (.fixed witness4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK43 : verified residuals (phaseAt 7) (rawAt 1) route43=true := by decide +kernel

def route44 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness129))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK44 : verified residuals (phaseAt 8) (rawAt 1) route44=true := by decide +kernel

def route45 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness133)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness188)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 1)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK45 : verified residuals (phaseAt 9) (rawAt 1) route45=true := by decide +kernel

def route46 : Route := (.fixed witness5)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK46 : verified residuals (phaseAt 10) (rawAt 1) route46=true := by decide +kernel

def route47 : Route := (.fixed witness6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK47 : verified residuals (phaseAt 11) (rawAt 1) route47=true := by decide +kernel

def route48 : Route := (.fixed witness7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK48 : verified residuals (phaseAt 12) (rawAt 1) route48=true := by decide +kernel

def route49 : Route := (.fixed witness8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK49 : verified residuals (phaseAt 13) (rawAt 1) route49=true := by decide +kernel

def route50 : Route := (.fixed witness9)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK50 : verified residuals (phaseAt 14) (rawAt 1) route50=true := by decide +kernel

def route51 : Route := (.fixed witness10)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK51 : verified residuals (phaseAt 15) (rawAt 1) route51=true := by decide +kernel

def route52 : Route := (.fixed witness11)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK52 : verified residuals (phaseAt 16) (rawAt 1) route52=true := by decide +kernel

def route53 : Route := (.fixed witness12)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK53 : verified residuals (phaseAt 17) (rawAt 1) route53=true := by decide +kernel

def route54 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness134)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness189)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 2)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK54 : verified residuals (phaseAt 18) (rawAt 1) route54=true := by decide +kernel

def route55 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness135)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness190)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 3)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK55 : verified residuals (phaseAt 19) (rawAt 1) route55=true := by decide +kernel

def route56 : Route := (.fixed witness13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK56 : verified residuals (phaseAt 20) (rawAt 1) route56=true := by decide +kernel

def route57 : Route := (.fixed witness14)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK57 : verified residuals (phaseAt 21) (rawAt 1) route57=true := by decide +kernel

def route58 : Route := (.fixed witness15)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK58 : verified residuals (phaseAt 22) (rawAt 1) route58=true := by decide +kernel

def route59 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.fixed witness130))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK59 : verified residuals (phaseAt 23) (rawAt 1) route59=true := by decide +kernel

def route60 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness136)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness191)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 4)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK60 : verified residuals (phaseAt 24) (rawAt 1) route60=true := by decide +kernel

def route61 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness137)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness192)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 5)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK61 : verified residuals (phaseAt 25) (rawAt 1) route61=true := by decide +kernel

def route62 : Route := (.fixed witness16)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK62 : verified residuals (phaseAt 26) (rawAt 1) route62=true := by decide +kernel

def route63 : Route := (.fixed witness17)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK63 : verified residuals (phaseAt 27) (rawAt 1) route63=true := by decide +kernel

def route64 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness138)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness193)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 6)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK64 : verified residuals (phaseAt 28) (rawAt 1) route64=true := by decide +kernel

def route65 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness139)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness194)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 7)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK65 : verified residuals (phaseAt 29) (rawAt 1) route65=true := by decide +kernel

def route66 : Route := (.fixed witness18)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK66 : verified residuals (phaseAt 30) (rawAt 1) route66=true := by decide +kernel

def route67 : Route := (.fixed witness19)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK67 : verified residuals (phaseAt 31) (rawAt 1) route67=true := by decide +kernel

def route68 : Route := (.fixed witness20)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK68 : verified residuals (phaseAt 32) (rawAt 1) route68=true := by decide +kernel

def route69 : Route := (.fixed witness21)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK69 : verified residuals (phaseAt 33) (rawAt 1) route69=true := by decide +kernel

def route70 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness140)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness195)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 8)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK70 : verified residuals (phaseAt 34) (rawAt 1) route70=true := by decide +kernel

def route71 : Route := (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 2 2613 (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785]) (.fixed witness141)) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.split 3 2871 (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 2871, 3195, 3195, 3785]) (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785]) (.fixed witness196)) (.narrow (fromArrays #[1053, 1600, 2613, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (.held 9)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem routeOK71 : verified residuals (phaseAt 35) (rawAt 1) route71=true := by decide +kernel

theorem cover1 {m θ : Nat→ℝ} (H : Handler m θ) (q : Fin 36)
    (P : Pose (rawAt 1) (phaseAt q) m θ) : False := by
  fin_cases q
  · exact verified_exhausts_or_routes H P routeOK36
  · exact verified_exhausts_or_routes H P routeOK37
  · exact verified_exhausts_or_routes H P routeOK38
  · exact verified_exhausts_or_routes H P routeOK39
  · exact verified_exhausts_or_routes H P routeOK40
  · exact verified_exhausts_or_routes H P routeOK41
  · exact verified_exhausts_or_routes H P routeOK42
  · exact verified_exhausts_or_routes H P routeOK43
  · exact verified_exhausts_or_routes H P routeOK44
  · exact verified_exhausts_or_routes H P routeOK45
  · exact verified_exhausts_or_routes H P routeOK46
  · exact verified_exhausts_or_routes H P routeOK47
  · exact verified_exhausts_or_routes H P routeOK48
  · exact verified_exhausts_or_routes H P routeOK49
  · exact verified_exhausts_or_routes H P routeOK50
  · exact verified_exhausts_or_routes H P routeOK51
  · exact verified_exhausts_or_routes H P routeOK52
  · exact verified_exhausts_or_routes H P routeOK53
  · exact verified_exhausts_or_routes H P routeOK54
  · exact verified_exhausts_or_routes H P routeOK55
  · exact verified_exhausts_or_routes H P routeOK56
  · exact verified_exhausts_or_routes H P routeOK57
  · exact verified_exhausts_or_routes H P routeOK58
  · exact verified_exhausts_or_routes H P routeOK59
  · exact verified_exhausts_or_routes H P routeOK60
  · exact verified_exhausts_or_routes H P routeOK61
  · exact verified_exhausts_or_routes H P routeOK62
  · exact verified_exhausts_or_routes H P routeOK63
  · exact verified_exhausts_or_routes H P routeOK64
  · exact verified_exhausts_or_routes H P routeOK65
  · exact verified_exhausts_or_routes H P routeOK66
  · exact verified_exhausts_or_routes H P routeOK67
  · exact verified_exhausts_or_routes H P routeOK68
  · exact verified_exhausts_or_routes H P routeOK69
  · exact verified_exhausts_or_routes H P routeOK70
  · exact verified_exhausts_or_routes H P routeOK71
end A023393CoarseInventory
#print axioms A023393CoarseInventory.cover1
