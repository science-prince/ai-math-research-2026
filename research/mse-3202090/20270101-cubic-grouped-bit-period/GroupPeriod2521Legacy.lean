import GroupPeriod2521Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem legacy_2521_ready : CubicForbiddenBatch.verify old2521=true := by decide +kernel
#print axioms legacy_2521_ready
