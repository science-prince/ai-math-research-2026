import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table0_2 : Array Plan := #[
  (.cycle 6 [500001,1212793,1711058,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [1711058,4500009,5127861,5627862,6127863,2550377,684003,1212793]),
  (.cycle 1 [1212793,1711058,2205410,2702665,684003]),
  (.cycle 2 [1711058,2205410,2702665,684003,1212793]),
  (.cycle 6 [500001,1212793,1711058,2705411,5550383,6127863,6627864,3114012]),
  (.cycle 2 [1711058,2705411,2202664,684003,1212793]),
  (.cycle 6 [500001,1212793,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [2207466,4500009,5127861,5627862,6127863,2550377,684003,1212793]),
  (.cycle 1 [1212793,2207466,1705409,2705411,684003]),
  (.cycle 2 [2207466,1705409,2705411,684003,1212793]),
  (.cycle 6 [500001,1212793,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [2207466,2702665,1705409,700146,1212793]),
  (.cycle 1 [1212793,2707467,1705409,2205410,684003]),
  (.cycle 2 [2707467,1705409,2205410,684003,1212793]),
  (.cycle 1 [1212793,2707467,2202664,1705409,700146]),
  (.cycle 6 [3614013,4127859,4627860,5127861,5627862,2000004,1705409,700146,3000006]),
  (.cycle 6 [500001,1700148,1211057,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 3 [1211057,4500009,5127861,5627862,6127863,2550377,684003,1700148]),
  (.cycle 1 [1700148,1211057,2207466,2702665,684003]),
  (.cycle 3 [1211057,2207466,2702665,684003,1700148]),
  (.cycle 6 [500001,1700148,1211057,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [1666832,1211057,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [500001,1700148,2205410,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 3 [2205410,4500009,5127861,5627862,6127863,2550377,684003,1700148]),
  (.cycle 1 [1700148,2205410,1207464,2707467,684003]),
  (.cycle 3 [2205410,1207464,2707467,684003,1700148]),
  (.cycle 6 [500001,2184006,1207464,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 4 [1207464,4500009,5127861,5627862,6127863,2550377,684003,2184006]),
  (.split 2 2613 (.cycle 1 [2184006,1212045,238376,937670]) (.split 3 2871 (.cycle 1 [2184006,1211279,133733,1633736,2711282,684003]) (.split 4 3033 (.cycle 1 [2212964,1213901,1713902,2707493,684003]) (.split 5 3154 (.cycle 1 [2191664,1209172,1711058,2706939,691661]) (.split 4 3114 (.cycle 1 [2198904,1210781,1711058,2705411,684003]) (.split 4 3154 (.cycle 1 [2191664,1209172,1711058,2705411,684003]) (.split 4 3174 (.cycle 1 [2187960,4059142,4627860,5127861,5627862,6127863,2559139,684003]) (.cycle 1 [2184006,4062846,4627860,5127861,5627862,6127863,2562843,684003])))))))),
  (.split 5 3154 (.cycle 4 [1209172,1711058,2706939,691661,2191664]) (.split 5 3174 (.cycle 4 [1208346,1711058,2706201,687957,2187960]) (.cycle 6 [3614013,4127859,4627860,5127861,5627862,6127863,2562843,684003,3000006]))),
  (.cycle 6 [500001,2184006,1207464,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1207464,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [500001,2184006,1705409,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 4 [1705409,4500009,5127861,5627862,6127863,2550377,684003,2184006]),
  (.split 2 2613 (.cycle 1 [437669,1238378,2712048,684003]) (.split 3 2871 (.cycle 1 [2184006,1711280,133733,1133735,2711282,684003]) (.split 4 3033 (.cycle 1 [2212964,1713902,1213901,2707493,684003]) (.split 5 3154 (.cycle 1 [2191664,1706937,1211057,2709175,691661]) (.split 4 3114 (.cycle 1 [2198904,1708369,1211057,2707467,684003]) (.split 4 3154 (.cycle 1 [2191664,1706937,1211057,2707467,684003]) (.split 4 3174 (.cycle 1 [2187960,4059142,4627860,5127861,5627862,6127863,2559139,684003]) (.cycle 1 [2184006,4062846,4627860,5127861,5627862,6127863,2562843,684003])))))))),
  (.split 5 3154 (.cycle 4 [1706937,1211057,2709175,691661,2191664]) (.split 5 3174 (.cycle 4 [1706199,1211057,2708349,687957,2187960]) (.cycle 6 [3614013,4127859,4627860,5127861,5627862,6127863,2562843,684003,3000006])))]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check0_2 : (List.finRange 36).all (fun q => almostFull 2 q || checked (phaseAt q) (rawAt 2) (table0_2[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close0_2 (q : Fin 36) (non : almostFull 2 q=false) {m θ : Nat→ℝ}
    (P : Pose (rawAt 2) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check0_2 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close0_2
