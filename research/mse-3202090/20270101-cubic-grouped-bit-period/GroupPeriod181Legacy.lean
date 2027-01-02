import GroupPeriod181Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem legacy_181_ready : CubicForbiddenBatch.verify old181=true := by decide +kernel
#print axioms legacy_181_ready
