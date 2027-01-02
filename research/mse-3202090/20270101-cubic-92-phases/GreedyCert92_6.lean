import GreedyUnionMarks
namespace GreedyCoarse92
open CubicSevenFinePhases CubicOneWholePhase CubicGreedyCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks30 : List Nat := [8244154, 8247254, 8248584, 8251500, 8260180, 8269189, 8269374, 8278615, 8280420, 8285880, 8291110, 8292005, 8297710, 8305194, 8308305, 8308749, 8315540, 8318389, 8320054, 8341600, 8342094, 8346210, 8354810, 8355275, 8362229, 8365744, 8366220, 8373765, 8380664, 8389495, 8391689, 8393400, 8396904, 8397684, 8397989, 8403459, 8406330, 8406784, 8407764, 8410890, 8413445, 8416479, 8422324, 8428674, 8428715, 8434165, 8437080, 8441039, 8442414, 8445449, 8446335, 8446860, 8450800, 8458165, 8462134, 8464289, 8465354, 8467464, 8480585, 8484239, 8484260, 8489399, 8491099, 8495089]
def certs30 : List Decision360 := [.factor 1861,.factor 643,.direct 88 1,.direct 367 2,.factor 5233,.direct 56 1,.refine7 #[.period 0 1,.period 1 1,.period 0 1,.period 0 1,.period 0 1,.period 1 1,.period 0 1],.refine7 #[.period 32 1,.period 0 1,.period 1 1,.period 1 1,.period 26 1,.period 345 1,.period 68 1],.direct 4 1,.direct 17 1,.direct 8 1,.factor 1069,.direct 88 1,.direct 2 1,.direct 17 1,.direct 289 1,.factor 2089,.direct 142 1,.direct 11 1,.direct 17 1,.direct 247 1,.refine7 #[.period 18 1,.period 3 1,.period 7 1,.period 26 1,.period 38 1,.period 0 1,.period 3 1],.direct 136 1,.factor 13003,.factor 3259,.direct 202 1,.direct 53 1,.direct 82 1,.factor 13841,.refine7 #[.period 1 1,.period 3 1,.period 6 1,.period 1 1,.period 6 1,.period 1 1,.period 26 1],.direct 439 3,.factor 6301,.direct 88 1,.direct 116 1,.direct 4 1,.factor 6569,.factor 2029,.direct 25 1,.direct 159 1,.direct 1 1,.direct 97 1,.factor 911,.refine7 #[.period 0 1,.period 6 2,.period 18 1,.period 3 1,.period 1 1,.period 26 1,.period 0 1],.direct 38 1,.direct 152 1,.direct 150 1,.factor 941,.direct 142 2,.direct 147 1,.direct 255 1,.factor 9601,.direct 79 1,.direct 2 1,.factor 13883,.direct 38 1,.direct 2 1,.refine7 #[.period 26 1,.period 1 1,.period 0 1,.period 3 1,.period 0 1,.period 1 1,.period 3 1],.factor 1237,.factor 4219,.direct 42 1,.direct 10 1,.factor 4013,.direct 205 1,.direct 15 1]
theorem packet30 : checked360 2944 92 unionMarks ks30 certs30=true := by decide +kernel
def obj30 : CheckedCoarse 2944 92 := pack360 2944 92 unionMarks ks30 certs30 packet30
#print axioms packet30
def ks31 : List Nat := [8501200, 8514269, 8516635, 8522705, 8524385, 8529575, 8541839, 8544114, 8545734, 8550655, 8551594]
def certs31 : List Decision360 := [.factor 2579,.direct 65 1,.direct 432 1,.factor 14173,.direct 34 1,.direct 106 1,.direct 2 1,.direct 24 1,.factor 6857,.factor 11047,.direct 257 1]
theorem packet31 : checked360 2944 92 unionMarks ks31 certs31=true := by decide +kernel
def obj31 : CheckedCoarse 2944 92 := pack360 2944 92 unionMarks ks31 certs31 packet31
#print axioms packet31
end GreedyCoarse92
