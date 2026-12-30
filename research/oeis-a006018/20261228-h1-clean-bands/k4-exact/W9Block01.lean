import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard626 : fastAdvance 15 125 501 state501 = state626 := by decide +kernel
theorem shard751 : fastAdvance 15 125 626 state626 = state751 := by decide +kernel
theorem shard876 : fastAdvance 15 125 751 state751 = state876 := by decide +kernel
theorem shard1001 : fastAdvance 15 125 876 state876 = state1001 := by decide +kernel
end WiderTripodBand
