import WiderH2AdaptiveDevCore

namespace WiderH2RankABOriginalV1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exact13365 : WiderH2Route.verifyBlock 13365 32 34616571931997708712492650990472557307031270983725608507024481233993728 = true :=
  by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exact18997 : WiderH2Route.verifyBlock 18997 32 2738613139127779159140725675213687538219434727297824215924257663960327129862 = true :=
  by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exact15029 : WiderH2Route.verifyBlock 15029 32 1766847699943187395283595028781130240468436985943214243166152864171622401 = true :=
  by decide +kernel

end WiderH2RankABOriginalV1

#print axioms WiderH2RankABOriginalV1.exact13365
#print axioms WiderH2RankABOriginalV1.exact18997
#print axioms WiderH2RankABOriginalV1.exact15029
