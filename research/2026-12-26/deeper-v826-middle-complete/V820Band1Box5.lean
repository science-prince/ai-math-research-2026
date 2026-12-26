import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table1_5 : Array Plan := #[
  (.cycle 6 [500001,1213300,1711819,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [1711819,4500009,5127861,5627862,6127863,2550377,686271,1213300]),
  (.cycle 1 [1213300,1711819,2206373,2703456,686271]),
  (.cycle 2 [1711819,2206373,2703456,686271,1213300]),
  (.cycle 6 [500001,1213300,1711819,2706374,5550383,6127863,6627864,3116003]),
  (.cycle 2 [1711819,2706374,2203455,686271,1213300]),
  (.cycle 6 [500001,1213300,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,4500009,5127861,5627862,6127863,2550377,686271,1213300]),
  (.cycle 1 [1213300,2208054,1706372,2706374,686271]),
  (.cycle 2 [2208054,1706372,2706374,686271,1213300]),
  (.cycle 6 [500001,1213300,2208054,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 2 [2208054,2703456,1706372,703145,1213300]),
  (.cycle 1 [1213300,2708055,1706372,2206373,686271]),
  (.cycle 6 [3616004,4127859,4627860,2550377,1706372,2206373,686271,3000006]),
  (.cycle 1 [1213300,2708055,2203455,1706372,703145]),
  (.cycle 6 [3616004,4127859,4627860,5127861,5627862,2000004,1706372,703145,3000006]),
  (.cycle 6 [500001,1703147,1211818,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 3 [1211818,4500009,5127861,5627862,6127863,2550377,686271,1703147]),
  (.cycle 1 [1703147,1211818,2208054,2703456,686271]),
  (.cycle 3 [1211818,2208054,2703456,686271,1703147]),
  (.cycle 6 [500001,1703147,1211818,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 3 [1211818,2708055,2203455,686271,1703147]),
  (.cycle 6 [500001,1703147,2206373,4500009,5127861,5627862,6127863,6627864,3116003]),
  (.cycle 3 [2206373,4500009,5127861,5627862,6127863,2550377,686271,1703147]),
  (.cycle 1 [1703147,2206373,1208052,2708055,686271]),
  (.cycle 3 [2206373,1208052,2708055,686271,1703147]),
  (.cycle 1 [2186274,1208052,135313,1608661,2706374,686271]),
  (.cycle 4 [1208052,135313,1608661,2706374,686271,2186274]),
  (.cycle 1 [2186274,1208052,135313,1608661,2706374,686271]),
  (.cycle 4 [1208052,135313,1608661,2706374,686271,2186274]),
  (.cycle 6 [500001,2186274,1208052,2708055,5550383,6127863,6627864,3116003]),
  (.cycle 4 [1208052,2708055,1706372,703145,2186274]),
  (.cycle 1 [2186274,1706372,108658,1135315,2708055,686271]),
  (.cycle 4 [1706372,108658,1135315,2708055,686271,2186274]),
  (.cycle 1 [2186274,1706372,108658,1135315,2708055,686271]),
  (.cycle 4 [1706372,108658,1135315,2708055,686271,2186274])]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check1_5 : (List.finRange 36).all (fun q => almostFull 5 q || checked (phaseAt q) (middleAt 5) (table1_5[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close1_5 (q : Fin 36) (non : almostFull 5 q=false) {m θ : Nat→ℝ}
    (P : Pose (middleAt 5) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check1_5 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close1_5
