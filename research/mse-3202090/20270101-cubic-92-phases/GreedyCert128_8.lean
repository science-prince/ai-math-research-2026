import GreedyUnionMarks
namespace GreedyCoarse128
open CubicSevenFinePhases CubicOneWholePhase CubicGreedyCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks40 : List Nat := [8484030, 8484145, 8488209, 8491415, 8496420, 8501330, 8503059, 8514724, 8515760, 8516349, 8519205, 8522029, 8523625, 8527825, 8531559, 8532049, 8533030, 8539459, 8539949, 8543445]
def certs40 : List Decision360 := [.refine7 #[.period 1 1,.period 7 1,.period 18 1,.period 1 1,.period 0 1,.period 7 1,.period 0 1],.direct 133 1,.factor 2903,.factor 653,.factor 6947,.direct 14 1,.direct 24 2,.refine7 #[.period 32 2,.period 38 1,.period 7 1,.period 6 1,.period 32 2,.period 6 1,.period 6 1],.factor 6793,.factor 2131,.direct 61 1,.factor 2039,.direct 93 1,.direct 103 1,.direct 229 1,.direct 35 1,.factor 6329,.factor 853,.factor 4153,.direct 20 1]
theorem packet40 : checked360 2944 128 unionMarks ks40 certs40=true := by decide +kernel
def obj40 : CheckedCoarse 2944 128 := pack360 2944 128 unionMarks ks40 certs40 packet40
#print axioms packet40
end GreedyCoarse128
