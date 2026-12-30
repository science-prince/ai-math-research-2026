import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard6126 : fastAdvance 15 125 6001 state6001 = state6126 := by decide +kernel
theorem shard6251 : fastAdvance 15 125 6126 state6126 = state6251 := by decide +kernel
theorem shard6252 : fastAdvance 15 1 6251 state6251 = state6252 := by decide +kernel
theorem strip : fastGood 15 45 6252 state6252 = true := by decide +kernel
end WiderTripodBand
