import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard5626 : fastAdvance 15 125 5501 state5501 = state5626 := by decide +kernel
theorem shard5751 : fastAdvance 15 125 5626 state5626 = state5751 := by decide +kernel
theorem shard5876 : fastAdvance 15 125 5751 state5751 = state5876 := by decide +kernel
theorem shard6001 : fastAdvance 15 125 5876 state5876 = state6001 := by decide +kernel
end WiderTripodBand
