import Anchors40
import Anchors50
import Anchors60
import Anchors70
import Anchors80
import Anchors90
import Anchors100
import Anchors110
import Anchors120
import Anchors130
import Anchors140
import Anchors150
import Anchors160
import Anchors170
import Anchors180
import Anchors190
import Anchors200
import Anchors210
import Anchors220
import Anchors230
import Anchors240
import Anchors250
import Anchors260
import Anchors270
import Anchors280
import Anchors290

namespace E1020

theorem chainAll (s : Nat) (hs : 40 ≤ s) (hs' : s ≤ 299) : Chain s 2 := by
  by_cases h40 : s ≤ 49
  · exact chain40_49 s (by omega) h40
  by_cases h50 : s ≤ 59
  · exact chain50_59 s (by omega) h50
  by_cases h60 : s ≤ 69
  · exact chain60_69 s (by omega) h60
  by_cases h70 : s ≤ 79
  · exact chain70_79 s (by omega) h70
  by_cases h80 : s ≤ 89
  · exact chain80_89 s (by omega) h80
  by_cases h90 : s ≤ 99
  · exact chain90_99 s (by omega) h90
  by_cases h100 : s ≤ 109
  · exact chain100_109 s (by omega) h100
  by_cases h110 : s ≤ 119
  · exact chain110_119 s (by omega) h110
  by_cases h120 : s ≤ 129
  · exact chain120_129 s (by omega) h120
  by_cases h130 : s ≤ 139
  · exact chain130_139 s (by omega) h130
  by_cases h140 : s ≤ 149
  · exact chain140_149 s (by omega) h140
  by_cases h150 : s ≤ 159
  · exact chain150_159 s (by omega) h150
  by_cases h160 : s ≤ 169
  · exact chain160_169 s (by omega) h160
  by_cases h170 : s ≤ 179
  · exact chain170_179 s (by omega) h170
  by_cases h180 : s ≤ 189
  · exact chain180_189 s (by omega) h180
  by_cases h190 : s ≤ 199
  · exact chain190_199 s (by omega) h190
  by_cases h200 : s ≤ 209
  · exact chain200_209 s (by omega) h200
  by_cases h210 : s ≤ 219
  · exact chain210_219 s (by omega) h210
  by_cases h220 : s ≤ 229
  · exact chain220_229 s (by omega) h220
  by_cases h230 : s ≤ 239
  · exact chain230_239 s (by omega) h230
  by_cases h240 : s ≤ 249
  · exact chain240_249 s (by omega) h240
  by_cases h250 : s ≤ 259
  · exact chain250_259 s (by omega) h250
  by_cases h260 : s ≤ 269
  · exact chain260_269 s (by omega) h260
  by_cases h270 : s ≤ 279
  · exact chain270_279 s (by omega) h270
  by_cases h280 : s ≤ 289
  · exact chain280_289 s (by omega) h280
  exact chain290_299 s (by omega) hs'

theorem ratio_all {s p y : Nat} (hs : 40 ≤ s) (hs' : s ≤ 299) (hp : 2 ≤ p)
    (hy : p+s ≤ y) (hscale : slope s * s * p ≤ 1000 * (y+1)) :
    p*(s+1)*falling y s ≤ cap p s * falling (y-p) s :=
  (chainAll s hs hs').ratio hp hp hy hscale

#print axioms ratio_all

end E1020
