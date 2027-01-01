import CoarseInputs
import CoarsePacked
import CoarsePackedData
namespace CubicPacked360Fixture
open CubicPackedCoarse CubicPhase104mod360
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
theorem identicalExactCoarseCandidates :
    packedCandidates 2944 8554514 24 104 smallSeeds atlas=expected := by decide +kernel
#print axioms identicalExactCoarseCandidates
end CubicPacked360Fixture
