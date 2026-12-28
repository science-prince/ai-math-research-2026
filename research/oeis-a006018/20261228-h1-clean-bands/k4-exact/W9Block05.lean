import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard2626 : fastAdvance 15 125 2501 state2501 = state2626 := by decide +kernel
theorem shard2751 : fastAdvance 15 125 2626 state2626 = state2751 := by decide +kernel
theorem shard2876 : fastAdvance 15 125 2751 state2751 = state2876 := by decide +kernel
theorem shard3001 : fastAdvance 15 125 2876 state2876 = state3001 := by decide +kernel
end WiderTripodBand
