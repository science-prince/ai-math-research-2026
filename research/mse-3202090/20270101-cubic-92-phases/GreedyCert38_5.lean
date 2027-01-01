import GreedyUnionMarks
namespace GreedyCoarse38
open CubicSevenFinePhases CubicOneWholePhase CubicGreedyCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks25 : List Nat := [8500948, 8501768, 8509118, 8510080, 8521528, 8533030, 8553648]
def certs25 : List Decision360 := [.factor 1949,.direct 84 2,.direct 208 1,.direct 165 1,.direct 86 1,.factor 6329,.direct 38 1]
theorem packet25 : checked360 2944 38 unionMarks ks25 certs25=true := by decide +kernel
def obj25 : CheckedCoarse 2944 38 := pack360 2944 38 unionMarks ks25 certs25 packet25
#print axioms packet25
end GreedyCoarse38
