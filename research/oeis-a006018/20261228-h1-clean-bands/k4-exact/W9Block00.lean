import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard126 : fastAdvance 15 125 1 (genesis 30) = state126 := by decide +kernel
theorem shard251 : fastAdvance 15 125 126 state126 = state251 := by decide +kernel
theorem shard376 : fastAdvance 15 125 251 state251 = state376 := by decide +kernel
theorem shard501 : fastAdvance 15 125 376 state376 = state501 := by decide +kernel
end WiderTripodBand
