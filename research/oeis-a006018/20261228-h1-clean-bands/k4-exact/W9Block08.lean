import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard4126 : fastAdvance 15 125 4001 state4001 = state4126 := by decide +kernel
theorem shard4251 : fastAdvance 15 125 4126 state4126 = state4251 := by decide +kernel
theorem shard4376 : fastAdvance 15 125 4251 state4251 = state4376 := by decide +kernel
theorem shard4501 : fastAdvance 15 125 4376 state4376 = state4501 := by decide +kernel
end WiderTripodBand
