import GroupPeriod37Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem legacy_37_ready : CubicForbiddenBatch.verify old37=true := by decide +kernel
#print axioms legacy_37_ready
