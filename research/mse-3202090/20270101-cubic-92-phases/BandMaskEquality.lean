import BandsData
namespace CubicBandFixture
open CubicFactorBands CubicPeriodicComposite CubicPhase104mod360
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
theorem exactWholeFactorWord : blocks 2944 8554514 grouped34=compositeMask 2944 8554514 smallSeeds :=
  by decide +kernel
#print axioms exactWholeFactorWord
end CubicBandFixture
