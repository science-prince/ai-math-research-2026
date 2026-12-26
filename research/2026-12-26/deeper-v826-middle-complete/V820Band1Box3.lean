import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table1_3 : Array Plan := #[
  (.cycle 6 [500001,1183502,1711819,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.split 0 1341 (.cycle 2 [1711819,132050,984399,1193076]) (.cycle 2 [1711819,153161,969490,1183502])),
  (.split 0 1341 (.cycle 1 [1193076,1711819,132050,984399]) (.cycle 6 [500001,1183502,1711819,153161,2120766,2703456,3176487])),
  (.split 0 1341 (.cycle 2 [1711819,132050,984399,1193076]) (.cycle 6 [3616004,4127859,4627860,1500003,153161,2120766,2703456,3176487])),
  (.cycle 6 [500001,1183502,1711819,132050,2589199,5550383,6127863,6627864,3116003]),
  (.split 0 1341 (.cycle 2 [1711819,132050,984399,1193076]) (.cycle 6 [1133416,1711819,153161,2620767,5550383,6127863,6627864,3116003])),
  (.cycle 6 [500001,1183502,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.split 2 2612 (.cycle 2 [2213341,4500009,5127861,5627862,6127863,2550377,641154,1273600]) (.cycle 6 [1165073,2208054,4500009,5127861,5627862,6127863,6627864,3116003])),
  (.split 0 1341 (.cycle 6 [500001,1193076,2208054,89194,1632053,2706374,3176487]) (.cycle 6 [500001,1183502,2208054,120762,1653164,2706374,3176487])),
  (.split 3 2862 (.cycle 2 [2212095,89194,1704638,2712096,641154,1222817]) (.split 4 3022 (.cycle 6 [3616004,4127859,4627860,2000004,156652,1656655,2708299,3176487]) (.split 4 3102 (.cycle 6 [3616004,4127859,4627860,2015504,127275,1632053,2706374,3176487]) (.cycle 6 [3616004,4127859,4627860,2047671,89194,1632053,2706374,3176487])))),
  (.cycle 6 [500001,1183502,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.split 2 2612 (.cycle 2 [2213341,2703456,1706372,668139,1273600]) (.cycle 6 [1165073,2208054,4500009,5127861,5627862,6127863,6627864,3116003])),
  (.cycle 6 [3616004,4127859,4627860,2550377,89194,1632053,2206373,3172359]),
  (.cycle 6 [3616004,4127859,4627860,2550377,89194,1632053,2206373,3172359]),
  (.split 3 2862 (.cycle 1 [1222817,2712096,2203455,1712094,722816]) (.cycle 6 [3616004,4127859,4627860,5127861,5627862,2000004,1706372,3173141])),
  (.cycle 6 [3616004,4127859,4627860,5127861,5627862,2000004,1706372,668139,3000006]),
  (.cycle 6 [500001,1668141,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [1666063,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 1 [1668141,1211818,153594,969490]),
  (.cycle 3 [1211818,153594,969490,1668141]),
  (.cycle 6 [500001,1668141,1211818,153594,2589199,5550383,6127863,6627864,3116003]),
  (.cycle 6 [1666063,1211818,153594,2589199,5550383,6127863,6627864,3116003]),
  (.cycle 6 [500001,469489,1153596,2708055,3176487]),
  (.split 3 2862 (.cycle 3 [2212095,89194,1204637,2712096,641154,1722818]) (.cycle 6 [1673138,2206373,4500009,5127861,5627862,6127863,6627864,3116003])),
  (.cycle 6 [500001,469489,1153596,2708055,3176487]),
  (.split 3 2862 (.cycle 3 [2212095,89194,1204637,2712096,641154,1722818]) (.cycle 6 [1673138,2206373,89194,1153596,2708055,3176487])),
  (.cycle 6 [2172357,1208052,153594,1632053,2706374,3176487]),
  (.cycle 6 [2172357,1208052,153594,1632053,2706374,3176487]),
  (.cycle 6 [2172357,1208052,153594,1632053,2706374,3176487]),
  (.cycle 6 [2172357,1208052,153594,1632053,2706374,3176487]),
  (.cycle 6 [2172357,1208052,153594,2589199,5550383,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,153594,2589199,5550383,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1706372,132050,1153596,2708055,3176487]),
  (.cycle 6 [2172357,1706372,132050,1153596,2708055,3176487]),
  (.cycle 6 [2172357,1706372,132050,1153596,2708055,3176487]),
  (.cycle 6 [2172357,1706372,132050,1153596,2708055,3176487])]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check1_3 : (List.finRange 36).all (fun q => almostFull 3 q || checked (phaseAt q) (middleAt 3) (table1_3[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close1_3 (q : Fin 36) (non : almostFull 3 q=false) {m θ : Nat→ℝ}
    (P : Pose (middleAt 3) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check1_3 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close1_3
