import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table1_0 : Array Plan := #[
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0),
  (.order 0)]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check1_0 : (List.finRange 36).all (fun q => almostFull 0 q || checked (phaseAt q) (middleAt 0) (table1_0[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close1_0 (q : Fin 36) (non : almostFull 0 q=false) {m θ : Nat→ℝ}
    (P : Pose (middleAt 0) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check1_0 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close1_0
