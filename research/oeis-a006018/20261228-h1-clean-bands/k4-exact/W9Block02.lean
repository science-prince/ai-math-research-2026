import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard1126 : fastAdvance 15 125 1001 state1001 = state1126 := by decide +kernel
theorem shard1251 : fastAdvance 15 125 1126 state1126 = state1251 := by decide +kernel
theorem shard1376 : fastAdvance 15 125 1251 state1251 = state1376 := by decide +kernel
theorem shard1501 : fastAdvance 15 125 1376 state1376 = state1501 := by decide +kernel
end WiderTripodBand
