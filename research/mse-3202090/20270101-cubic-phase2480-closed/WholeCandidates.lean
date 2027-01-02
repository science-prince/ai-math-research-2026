import WholeInputs
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 60000
set_option maxHeartbeats 95000000
theorem exactCandidates :
    phaseCandidates 2944 8554514 24 2480 smallSeeds firstModuli=expected := by decide +kernel
theorem exactly1031 : expected.length=1031 := by decide +kernel
#print axioms exactCandidates
#print axioms exactly1031
end CubicPhase2480
