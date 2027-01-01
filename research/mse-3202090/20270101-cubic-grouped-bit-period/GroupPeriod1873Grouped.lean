import GroupPeriod1873Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem grouped_1873_ready : CubicForbiddenGroupBit.verifyGrouped compact1873=true := by decide +kernel
theorem grouped_1873_old :
    CubicForbiddenBatch.verify compact1873.expand=true :=
  CubicForbiddenGroupBit.grouped_expands _ grouped_1873_ready
#print axioms grouped_1873_ready
#print axioms grouped_1873_old
