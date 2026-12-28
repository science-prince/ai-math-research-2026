import W9States
namespace WiderTripodBand
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem shard4626 : fastAdvance 15 125 4501 state4501 = state4626 := by decide +kernel
theorem shard4751 : fastAdvance 15 125 4626 state4626 = state4751 := by decide +kernel
theorem shard4876 : fastAdvance 15 125 4751 state4751 = state4876 := by decide +kernel
theorem shard5001 : fastAdvance 15 125 4876 state4876 = state5001 := by decide +kernel
end WiderTripodBand
