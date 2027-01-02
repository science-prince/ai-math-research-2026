import BandsData
import BalancedBench104
import CoarsePackedData
namespace CubicBandFixture
open CubicBalancedCover CubicFactorBands CubicPhase104mod360 CubicPacked360Fixture CubicBalancedBench104
set_option maxRecDepth 76000
set_option maxHeartbeats 120000000
theorem certifiedSameWholeWidth :
    covered (groupedLive 2944 8554514 360 104 grouped34 atlas) 8554514 coverKeys=true :=
  by decide +kernel
#print axioms certifiedSameWholeWidth
end CubicBandFixture
