import GroupPeriod37Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem grouped_37_ready : CubicForbiddenGroupBit.verifyGrouped compact37=true := by decide +kernel
theorem grouped_37_old :
    CubicForbiddenBatch.verify compact37.expand=true :=
  CubicForbiddenGroupBit.grouped_expands _ grouped_37_ready
#print axioms grouped_37_ready
#print axioms grouped_37_old
