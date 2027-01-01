import CoarseInputs
namespace CubicPhase104mod360
open CubicSevenFinePhases
set_option maxRecDepth 62000
set_option maxHeartbeats 100000000
theorem exactCoarseCandidates :
    coarseCandidates 2944 8554514 24 104 smallSeeds firstModuli=expected := by decide +kernel
theorem exactly2177 : expected.length=2177 := by decide +kernel
#print axioms exactCoarseCandidates
#print axioms exactly2177
end CubicPhase104mod360
