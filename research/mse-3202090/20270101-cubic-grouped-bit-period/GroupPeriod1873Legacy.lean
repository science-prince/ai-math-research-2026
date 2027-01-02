import GroupPeriod1873Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem legacy_1873_ready : CubicForbiddenBatch.verify old1873=true := by decide +kernel
#print axioms legacy_1873_ready
