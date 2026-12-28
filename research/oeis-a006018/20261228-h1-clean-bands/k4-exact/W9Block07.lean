import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard3626 : fastAdvance 15 125 3501 state3501 = state3626 := by decide +kernel
theorem shard3751 : fastAdvance 15 125 3626 state3626 = state3751 := by decide +kernel
theorem shard3876 : fastAdvance 15 125 3751 state3751 = state3876 := by decide +kernel
theorem shard4001 : fastAdvance 15 125 3876 state3876 = state4001 := by decide +kernel
end WiderTripodBand
