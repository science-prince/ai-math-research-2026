import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table1_1 : Array Plan := #[
  (.cycle 6 [500001,1205511,1711819,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [1711819,4500009,5127861,5627862,6127863,2550377,674591,1205511]),
  (.cycle 6 [500001,1205511,1711819,2206373,2703456,3176487]),
  (.cycle 2 [1711819,2206373,2703456,674591,1205511]),
  (.cycle 6 [500001,1205511,1711819,2706374,5550383,6127863,6627864,3116003]),
  (.cycle 2 [1711819,2706374,2203455,674591,1205511]),
  (.cycle 6 [500001,1205511,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,4500009,5127861,5627862,6127863,2550377,674591,1205511]),
  (.cycle 6 [500001,1205511,2208054,1706372,2706374,3176487]),
  (.cycle 2 [2208054,1706372,2706374,674591,1205511]),
  (.cycle 6 [500001,1205511,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,2703456,1706372,693977,1205511]),
  (.cycle 6 [3616004,4127859,4627860,2550377,1706372,2206373,3172359]),
  (.cycle 6 [3616004,4127859,4627860,2550377,1706372,2206373,674591,3000006]),
  (.cycle 1 [1205511,2708055,2203455,1706372,693977]),
  (.cycle 6 [3616004,4127859,4627860,5127861,5627862,2000004,1706372,693977,3000006]),
  (.cycle 6 [500001,1693979,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 3 [1211818,4500009,5127861,5627862,6127863,2550377,674591,1693979]),
  (.split 1 1650 (.split 0 1165 (.cycle 1 [1696515,1211818,107395,993144]) (.cycle 1 [1693979,1211818,122678,986705])) (.cycle 1 [1698881,1211818,2208054,2703456,680833])),
  (.split 1 1650 (.split 0 1165 (.cycle 3 [1211818,107395,993144,1696515]) (.cycle 3 [1211818,122678,986705,1693979])) (.cycle 3 [1211818,2208054,2703456,680833,1698881])),
  (.cycle 6 [500001,1693979,1211818,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [1666063,1211818,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [500001,1693979,2206373,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 3 [2206373,4500009,5127861,5627862,6127863,2550377,674591,1693979]),
  (.split 2 2612 (.cycle 6 [500001,474039,1246573,2713342,3176487]) (.split 3 2862 (.cycle 6 [500001,1736176,2212095,1212093,2712096,3176487]) (.split 2 2821 (.cycle 6 [500001,474039,1174869,2712892,3176487]) (.split 4 3022 (.cycle 6 [500001,1707228,2214712,1214710,2708299,3176487]) (.split 4 3102 (.split 4 3062 (.cycle 6 [500001,1699517,2211798,1212892,2708055,3176487]) (.cycle 6 [3616004,4127859,4627860,2035770,1211350,2708055,3176487])) (.cycle 6 [3616004,4127859,4627860,2047671,1208052,2708055,3176487])))))),
  (.split 2 2612 (.cycle 0 [1246573,2713342,674591,474039]) (.split 3 2862 (.cycle 3 [2212095,1212093,2712096,674591,1736176]) (.split 2 2821 (.cycle 0 [1174869,2712892,674591,474039]) (.split 4 3022 (.cycle 3 [2214712,1214710,2708299,674591,1707228]) (.split 3 2976 (.cycle 3 [2209498,1209496,2709499,674591,1715836]) (.split 4 3102 (.split 4 3062 (.cycle 3 [2211798,1212892,2708055,674591,1699517]) (.cycle 6 [3616004,4127859,4627860,2035770,1211350,2708055,3176487])) (.cycle 6 [3616004,4127859,4627860,2047671,1208052,2708055,3176487]))))))),
  (.cycle 6 [500001,2174594,1208052,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,4500009,5127861,5627862,6127863,6627864,3116003]),
  .unresolved,
  .unresolved,
  (.cycle 6 [500001,2174594,1208052,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [500001,2174594,1706372,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1706372,4500009,5127861,5627862,6127863,6627864,3116003]),
  .unresolved,
  .unresolved]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check1_1 : (List.finRange 36).all (fun q => almostFull 1 q || checked (phaseAt q) (middleAt 1) (table1_1[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close1_1 (q : Fin 36) (non : almostFull 1 q=false) {m θ : Nat→ℝ}
    (P : Pose (middleAt 1) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check1_1 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close1_1
