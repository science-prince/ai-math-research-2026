import GroupPeriod181Data
set_option maxRecDepth 28000 in
set_option maxHeartbeats 25000000 in
theorem grouped_181_ready : CubicForbiddenGroupBit.verifyGrouped compact181=true := by decide +kernel
theorem grouped_181_old :
    CubicForbiddenBatch.verify compact181.expand=true :=
  CubicForbiddenGroupBit.grouped_expands _ grouped_181_ready
#print axioms grouped_181_ready
#print axioms grouped_181_old
