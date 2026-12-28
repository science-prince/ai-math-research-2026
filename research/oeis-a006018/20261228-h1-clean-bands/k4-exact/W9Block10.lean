import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard5126 : fastAdvance 15 125 5001 state5001 = state5126 := by decide +kernel
theorem shard5251 : fastAdvance 15 125 5126 state5126 = state5251 := by decide +kernel
theorem shard5376 : fastAdvance 15 125 5251 state5251 = state5376 := by decide +kernel
theorem shard5501 : fastAdvance 15 125 5376 state5376 = state5501 := by decide +kernel
end WiderTripodBand
