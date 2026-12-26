import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table0_1 : Array Plan := #[
  (.cycle 6 [500001,1204937,1711058,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [1711058,4500009,5127861,5627862,6127863,2550377,671960,1204937]),
  (.cycle 6 [500001,1204937,1711058,2205410,2702665,3176956]),
  (.split 3 2871 (.cycle 2 [1726491,154107,974040,1234614]) (.split 2 2613 (.cycle 2 [1720915,2205410,2702665,671960,1277128]) (.split 2 2823 (.cycle 2 [1716957,2205410,2702665,671960,1242863]) (.split 2 2928 (.cycle 2 [1714245,2205410,2702665,671960,1224557]) (.split 4 3061 (.cycle 2 [1712826,2211870,2706730,671960,1204937]) (.cycle 2 [1711058,2205410,5535420,6127863,2550377,671960,1204937])))))),
  (.cycle 6 [500001,1204937,1711058,2705411,5550383,6127863,6627864,3114012]),
  (.split 2 2613 (.cycle 2 [1720915,2705411,2202664,671960,1277128]) (.cycle 6 [1165905,1711058,2705411,5550383,6127863,6627864,3114012])),
  (.cycle 6 [500001,1204937,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [2207466,4500009,5127861,5627862,6127863,2550377,671960,1204937]),
  (.cycle 6 [500001,1204937,2207466,1705409,2705411,3176956]),
  (.split 2 2613 (.cycle 2 [2212047,1705409,2705411,671960,1277128]) (.split 3 2871 (.cycle 2 [2211281,1711280,2711282,671960,1234614]) (.split 2 2823 (.cycle 2 [2212188,1705409,2705411,671960,1242863]) (.split 2 2928 (.cycle 2 [2210073,1705409,2705411,671960,1224557]) (.split 5 3154 (.cycle 2 [2209174,1706937,2706939,680818,1204937]) (.split 4 3061 (.cycle 2 [2212827,1711869,2706730,671960,1204937]) (.split 4 3128 (.cycle 2 [2210226,1707875,2705411,671960,1204937]) (.cycle 6 [3614013,4127859,4627860,2053797,1705409,2705411,3177125])))))))),
  (.cycle 6 [500001,1204937,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 2 [2207466,2702665,1705409,690553,1204937]),
  (.cycle 6 [3614013,4127859,4627860,2550377,1705409,2205410,3172988]),
  (.cycle 6 [3614013,4127859,4627860,2550377,1705409,2205410,3172988]),
  (.cycle 1 [1204937,2707467,2202664,1705409,690553]),
  (.cycle 6 [3614013,4127859,4627860,5127861,5627862,2000004,1705409,690553,3000006]),
  (.cycle 6 [500001,1690555,1211057,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 3 [1211057,4500009,5127861,5627862,6127863,2550377,671960,1690555]),
  (.split 2 2613 (.cycle 1 [1690555,1220914,246263,974040]) (.split 3 2871 (.cycle 1 [1734615,1226490,154107,974040]) (.split 4 3033 (.cycle 6 [500001,1705129,1213901,2213903,2707493,3176956]) (.cycle 6 [500001,1690555,1211057,2207466,5523047,6127863,6627864,3114012])))),
  (.split 2 2613 (.cycle 3 [1220914,246263,974040,1690555]) (.split 3 2871 (.cycle 3 [1226490,154107,974040,1734615]) (.split 2 2823 (.cycle 3 [1216956,174076,974040,1690555]) (.split 3 2989 (.cycle 3 [1217176,2208628,2702665,671960,1713429]) (.split 4 3092 (.split 1 1650 (.split 0 1165 (.cycle 3 [1211642,105728,993144,1696129]) (.cycle 3 [1211642,121267,986705,1693579])) (.cycle 3 [1211642,2211644,2705850,678396,1698507])) (.cycle 6 [1675865,1211057,2207466,5545046,6127863,6627864,3114012])))))),
  (.cycle 6 [500001,1690555,1211057,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [1666832,1211057,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [500001,1690555,2205410,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 3 [2205410,4500009,5127861,5627862,6127863,2550377,671960,1690555]),
  (.split 2 2613 (.cycle 6 [500001,474039,1246265,2712048,3176956]) (.split 3 2871 (.cycle 6 [500001,1734615,2211281,1211279,2711282,3176956]) (.split 2 2823 (.cycle 6 [500001,474039,1174078,2712189,3176956]) (.split 4 3033 (.cycle 6 [500001,1705129,2213903,1213901,2707493,3176956]) (.split 3 2989 (.cycle 6 [500001,1713429,2208628,1208626,2708629,3176956]) (.split 4 3114 (.split 4 3073 (.cycle 6 [500001,1697356,2211011,1212371,2707467,3176956]) (.cycle 6 [3614013,4127859,4627860,2039460,1210781,2707467,3176956])) (.cycle 6 [3614013,4127859,4627860,2050614,1207464,2707467,3176961]))))))),
  (.split 2 2613 (.cycle 0 [1246265,2712048,671960,474039]) (.split 3 2871 (.cycle 3 [2211281,1211279,2711282,671960,1734615]) (.split 2 2823 (.cycle 0 [1174078,2712189,671960,474039]) (.split 4 3033 (.cycle 3 [2213903,1213901,2707493,671960,1705129]) (.split 4 3114 (.split 4 3073 (.cycle 3 [2211011,1212371,2707467,671960,1697356]) (.cycle 6 [3614013,4127859,4627860,2039460,1210781,2707467,3176956])) (.cycle 6 [3614013,4127859,4627860,2050614,1207464,2707467,3176961])))))),
  (.cycle 6 [2172986,1207464,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1207464,4500009,5127861,5627862,6127863,6627864,3114012]),
  .unresolved,
  .unresolved,
  (.cycle 6 [2172986,1207464,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1207464,2707467,5550383,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1705409,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1705409,4500009,5127861,5627862,6127863,6627864,3114012]),
  .unresolved,
  .unresolved]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check0_1 : (List.finRange 36).all (fun q => almostFull 1 q || checked (phaseAt q) (rawAt 1) (table0_1[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close0_1 (q : Fin 36) (non : almostFull 1 q=false) {m θ : Nat→ℝ}
    (P : Pose (rawAt 1) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check0_1 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close0_1
