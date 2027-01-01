import GroupPeriod2521Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem grouped_2521_ready : CubicForbiddenGroupBit.verifyGrouped compact2521=true := by decide +kernel
theorem grouped_2521_old :
    CubicForbiddenBatch.verify compact2521.expand=true :=
  CubicForbiddenGroupBit.grouped_expands _ grouped_2521_ready
#print axioms grouped_2521_ready
#print axioms grouped_2521_old
