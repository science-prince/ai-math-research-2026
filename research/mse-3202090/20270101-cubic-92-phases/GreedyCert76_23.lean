import GreedyUnionMarks
namespace GreedyCoarse76
open CubicSevenFinePhases CubicOneWholePhase CubicGreedyCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks115 : List Nat := [8513835, 8517094, 8518060, 8519525, 8522404, 8522879, 8522990, 8525175, 8526099, 8528135, 8529509, 8530130, 8531134, 8531140, 8531755, 8534584, 8536390, 8536414, 8537004, 8537200, 8538145, 8538640, 8539520, 8539994, 8541699, 8542354, 8544195, 8545054, 8545470, 8545659, 8545980, 8547359, 8548099, 8548225, 8548415, 8548545, 8548729, 8549094, 8549119, 8549669, 8551965, 8552005, 8552294, 8552680, 8552689]
def certs115 : List Decision360 := [.factor 641,.direct 205 1,.factor 8039,.factor 631,.factor 4793,.direct 120 1,.factor 769,.direct 215 1,.factor 8039,.factor 3169,.direct 82 3,.direct 349 1,.factor 1259,.direct 125 1,.factor 2647,.direct 142 1,.direct 82 3,.direct 14 1,.factor 6829,.direct 267 1,.factor 1783,.factor 1997,.factor 829,.direct 14 1,.refine7 #[.period 3 1,.period 0 1,.period 1 1,.period 18 1,.period 1 1,.period 7 1,.period 7 1],.direct 141 1,.direct 35 1,.refine7 #[.period 6 1,.period 3 1,.period 0 1,.period 6 1,.period 1 1,.period 1 1,.period 0 1],.direct 12 1,.factor 1867,.direct 343 1,.factor 6113,.direct 132 1,.factor 1201,.factor 10391,.direct 114 1,.refine7 #[.period 0 1,.period 7 1,.period 3 1,.period 3 1,.period 3 1,.period 0 1,.period 6 1],.factor 5101,.factor 3631,.factor 4931,.direct 247 1,.factor 8641,.factor 919,.factor 2113,.factor 5023]
theorem packet115 : checked360 2944 76 unionMarks ks115 certs115=true := by decide +kernel
def obj115 : CheckedCoarse 2944 76 := pack360 2944 76 unionMarks ks115 certs115 packet115
#print axioms packet115
end GreedyCoarse76
