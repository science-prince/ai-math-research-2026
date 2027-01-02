import GroupPeriod2521SplitData
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem grouped2521_split_ready : CubicForbiddenGroupBit.verifyGrouped compact2521Split=true := by decide +kernel
theorem grouped2521_split_old : CubicForbiddenBatch.verify compact2521Split.expand=true :=
  CubicForbiddenGroupBit.grouped_expands _ grouped2521_split_ready
#print axioms grouped2521_split_ready
#print axioms grouped2521_split_old
