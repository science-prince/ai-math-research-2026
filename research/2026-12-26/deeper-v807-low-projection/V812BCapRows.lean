import V812BCapPrograms
import V812SeamRows
namespace A023393LowProjection

set_option maxRecDepth 25000 in
set_option maxHeartbeats 7500000 in
theorem b_cap_ready_3 : Ready seamRow3 ∧ bCapPrograms.all (programReady seamRow3)=true := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7500000 in
theorem b_cap_ready_4 : Ready seamRow4 ∧ bCapPrograms.all (programReady seamRow4)=true := by decide +kernel
end A023393LowProjection
#print axioms A023393LowProjection.b_cap_ready_3
#print axioms A023393LowProjection.b_cap_ready_4
