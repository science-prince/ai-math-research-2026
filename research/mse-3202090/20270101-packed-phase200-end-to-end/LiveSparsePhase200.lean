import LiveSparseKeys
import GroupCover200

namespace CubicSparsePhase200
open CubicFiniteSparseKeys CubicAugmentedCover CubicGroupFactorData CubicPacked360Fixture CubicBalancedCover

set_option maxRecDepth 85000 in
set_option maxHeartbeats 155000000 in
theorem exactKeys :
    positions 24 (augmented 2944 8554514 360 200 groups601 atlas GroupCoarse200.extras) =
      GroupCoarse200.coverKeys.positions := by decide +kernel

#print axioms exactKeys
end CubicSparsePhase200
