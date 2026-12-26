import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table1_4 : Array Plan := #[
  (.cycle 6 [500001,1200700,1711819,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [1711819,4500009,5127861,5627862,6127863,2550377,667397,1200700]),
  (.split 4 3005 (.cycle 6 [500001,1205963,1715974,145655,2145659,2708753,3176487]) (.split 4 3094 (.cycle 6 [500001,1200700,1711819,108658,2106634,2706255,3176487]) (.cycle 6 [500001,1200700,1711819,2206373,5545587,6127863,6627864,3116003]))),
  (.split 3 2862 (.cycle 2 [1727235,194084,939780,1233322]) (.split 2 2612 (.cycle 2 [1722070,2206373,2703456,667397,1276735]) (.split 4 3022 (.cycle 2 [1714711,138970,2138974,2708299,667397,1202534]) (.split 0 1310 (.split 3 2976 (.cycle 2 [1718165,156482,956411,1211716]) (.split 2 2821 (.cycle 2 [1717897,2206373,2703456,667397,1240763]) (.split 2 2926 (.cycle 2 [1715078,2206373,2703456,667397,1221376]) (.split 4 3102 (.split 4 3062 (.cycle 2 [1712893,121972,2121976,2707188,667397,1200700]) (.cycle 2 [1711819,108658,2102468,5535777,6127863,2550377,667397,1200700])) (.cycle 2 [1711819,2206373,5547678,6127863,2550377,667397,1200700]))))) (.cycle 2 [1711819,145539,2109874,2703456,667397,1200700]))))),
  (.cycle 6 [500001,1200700,1711819,2706374,5550383,6127863,6627864,3116003]),
  (.split 2 2612 (.cycle 2 [1722070,2706374,2203455,667397,1276735]) (.cycle 6 [1165073,1711819,2706374,5550383,6127863,6627864,3116003])),
  (.cycle 6 [500001,1200700,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,4500009,5127861,5627862,6127863,2550377,667397,1200700]),
  (.split 4 3005 (.cycle 6 [500001,1205963,2215975,145655,1645658,2708753,3176487]) (.split 4 3094 (.cycle 6 [500001,1200700,2211665,106630,1608661,2706374,3176487]) (.cycle 6 [3616004,4127859,4627860,2045580,1706372,2706374,3176487]))),
  (.split 4 3005 (.cycle 2 [2215975,145655,1645658,2708753,667397,1205963]) (.split 4 3094 (.cycle 2 [2211665,106630,1608661,2706374,667397,1200700]) (.cycle 6 [3616004,4127859,4627860,2045580,1706372,2706374,3176487]))),
  (.cycle 6 [500001,1200700,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,2703456,1706372,688339,1200700]),
  (.cycle 6 [3616004,4127859,4627860,2550377,1706372,2206373,3172359]),
  (.cycle 6 [3616004,4127859,4627860,2550377,1706372,2206373,3172359]),
  (.cycle 1 [1200700,2708055,2203455,1706372,688339]),
  (.cycle 6 [3616004,4127859,4627860,5127861,5627862,2000004,1706372,688339,3000006]),
  (.cycle 6 [500001,1688341,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [1666063,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.split 2 2612 (.cycle 1 [1688341,1222069,261994,939780]) (.split 4 3005 (.cycle 6 [500001,1705964,1215973,145655,2145659,2708753,3176487]) (.split 4 3094 (.cycle 6 [500001,1688341,1211818,135313,2106634,2706255,3176487]) (.cycle 6 [500001,1688341,1211818,2208054,5545587,6127863,6627864,3116003])))),
  (.split 2 2612 (.cycle 3 [1222069,261994,939780,1688341]) (.split 3 2862 (.cycle 3 [1227234,194084,939780,1733323]) (.split 4 3022 (.cycle 3 [1214710,138970,2138974,2708299,667397,1702535]) (.split 4 3102 (.cycle 3 [1211818,135313,2102468,2706015,667397,1688341]) (.cycle 6 [1673138,1211818,2208054,5547678,6127863,6627864,3116003]))))),
  (.cycle 6 [500001,1688341,1211818,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [1666063,1211818,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [500001,1688341,2206373,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.split 3 2862 (.cycle 3 [2212095,42412,1194086,2712096,667397,1733323]) (.cycle 6 [1673138,2206373,4500009,5127861,5627862,6127863,6627864,3116003])),
  (.split 4 3005 (.cycle 6 [500001,1705964,2215975,145655,1145657,2708753,3176487]) (.split 4 3094 (.cycle 6 [500001,1688341,2209665,106630,1135315,2708055,3176487]) (.cycle 6 [3616004,4127859,4627860,2045580,1208052,2708055,3176487]))),
  (.split 4 3005 (.cycle 3 [2215975,145655,1145657,2708753,667397,1705964]) (.split 4 3094 (.cycle 3 [2209665,106630,1135315,2708055,667397,1688341]) (.cycle 6 [3616004,4127859,4627860,2045580,1208052,2708055,3176487]))),
  (.cycle 6 [2172357,1208052,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,135313,1608661,2706374,3176487]),
  (.cycle 6 [2172357,1208052,135313,1608661,2706374,3176487]),
  (.cycle 6 [2172357,1208052,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1208052,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 6 [2172357,1706372,108658,1135315,2708055,3176487]),
  (.cycle 6 [2172357,1706372,108658,1135315,2708055,3176487]),
  (.cycle 6 [2172357,1706372,108658,1135315,2708055,3176487]),
  (.cycle 6 [2172357,1706372,108658,1135315,2708055,3176487])]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check1_4 : (List.finRange 36).all (fun q => almostFull 4 q || checked (phaseAt q) (middleAt 4) (table1_4[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close1_4 (q : Fin 36) (non : almostFull 4 q=false) {m θ : Nat→ℝ}
    (P : Pose (middleAt 4) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check1_4 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close1_4
