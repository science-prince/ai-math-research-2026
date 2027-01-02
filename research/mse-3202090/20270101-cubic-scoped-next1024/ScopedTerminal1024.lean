import ScopedCandidate1024
namespace CubicScoped1024
open CubicScopedCosetFinite CubicInitPhaseBlock
set_option maxRecDepth 48000
set_option maxHeartbeats 60000000
#time theorem all_tails_verified :
    checkCover 896 (CubicScopedCosetFinite.candidates 896 10 compositeSeeds checkedPeriods) tailPacket=true := by
  rw [exactly_21_survivors]; decide +kernel
theorem next1024_after896 (p m j : Nat) (hj : j<1024)
    (hp : NoFactors (25+24*(896+j))) (hm : m%6=2∨m%6=4) :
    p^3+(25+24*(896+j))≠(25+24*(896+j))^m+p :=
  CubicScopedCosetFinite.block_excludes p m 896 10 j compositeSeeds checkedPeriods tailPacket hj hm hp all_tails_verified
#print axioms all_tails_verified
#print axioms next1024_after896
end CubicScoped1024
