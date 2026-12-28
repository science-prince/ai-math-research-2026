import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard3126 : fastAdvance 15 125 3001 state3001 = state3126 := by decide +kernel
theorem shard3251 : fastAdvance 15 125 3126 state3126 = state3251 := by decide +kernel
theorem shard3376 : fastAdvance 15 125 3251 state3251 = state3376 := by decide +kernel
theorem shard3501 : fastAdvance 15 125 3376 state3376 = state3501 := by decide +kernel
end WiderTripodBand
