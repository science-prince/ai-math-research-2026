import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard2126 : fastAdvance 15 125 2001 state2001 = state2126 := by decide +kernel
theorem shard2251 : fastAdvance 15 125 2126 state2126 = state2251 := by decide +kernel
theorem shard2376 : fastAdvance 15 125 2251 state2251 = state2376 := by decide +kernel
theorem shard2501 : fastAdvance 15 125 2376 state2376 = state2501 := by decide +kernel
end WiderTripodBand
