import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard1626 : fastAdvance 15 125 1501 state1501 = state1626 := by decide +kernel
theorem shard1751 : fastAdvance 15 125 1626 state1626 = state1751 := by decide +kernel
theorem shard1876 : fastAdvance 15 125 1751 state1751 = state1876 := by decide +kernel
theorem shard2001 : fastAdvance 15 125 1876 state1876 = state2001 := by decide +kernel
end WiderTripodBand
