import V820CompactCore
namespace A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles
def table0_3 : Array Plan := #[
  (.cycle 6 [500001,1182746,1711058,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.split 0 1341 (.cycle 2 [1711058,125238,984399,1192400]) (.cycle 2 [1711058,147712,969490,1182746])),
  (.split 0 1341 (.cycle 1 [1192400,1711058,125238,984399]) (.cycle 6 [500001,1182746,1711058,147712,2115998,2702665,3176956])),
  (.split 0 1341 (.cycle 2 [1711058,125238,984399,1192400]) (.cycle 6 [3614013,4127859,4627860,1500003,147712,2115998,2702665,3176956])),
  (.cycle 6 [500001,1182746,1711058,125238,2582168,5550383,6127863,6627864,3114012]),
  (.split 0 1341 (.cycle 2 [1711058,125238,984399,1192400]) (.cycle 6 [1134756,1711058,147712,2615999,5550383,6127863,6627864,3114012])),
  (.cycle 6 [500001,1182746,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.split 2 2613 (.cycle 2 [2212047,4500009,5127861,5627862,6127863,2550377,637338,1273407]) (.split 2 2823 (.cycle 2 [2212188,4500009,5127861,5627862,6127863,2550377,637338,1231189]) (.cycle 6 [1172865,2207466,4500009,5127861,5627862,6127863,6627864,3114012]))),
  (.split 4 3011 (.cycle 6 [500001,1188477,2215528,160322,1660325,2708071,3176956]) (.split 4 3103 (.cycle 6 [500001,1182746,2211216,126870,1626873,2705529,3176956]) (.cycle 6 [3614013,4127859,4627860,2047925,82163,1625241,2705411,3176956]))),
  (.split 4 3011 (.cycle 6 [3614013,4127859,4627860,2000004,160322,1660325,2708071,3176956]) (.split 4 3103 (.cycle 6 [3614013,4127859,4627860,2000004,126870,1626873,2705529,3176956]) (.cycle 6 [3614013,4127859,4627860,2047925,82163,1625241,2705411,3176956]))),
  (.cycle 6 [500001,1182746,2207466,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.split 2 2613 (.cycle 2 [2212047,2702665,1705409,663493,1273407]) (.split 2 2823 (.cycle 2 [2212188,2702665,1705409,663493,1231189]) (.cycle 6 [1172865,2207466,4500009,5127861,5627862,6127863,6627864,3114012]))),
  (.cycle 6 [3614013,4127859,4627860,2550377,82163,1625241,2205410,3172988]),
  (.cycle 6 [3614013,4127859,4627860,2550377,82163,1625241,2205410,3172988]),
  (.split 3 2871 (.cycle 1 [1220855,2711282,2202664,1711280,720854]) (.cycle 6 [3614013,4127859,4627860,5127861,5627862,2000004,1705409,3173936])),
  (.split 0 1341 (.cycle 6 [3614013,4127859,4627860,5127861,5627862,2000004,1705409,675308,3000006]) (.cycle 6 [3614013,4127859,4627860,2550377,115994,2115998,1705409,3166835])),
  (.cycle 6 [1666832,1211057,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.cycle 6 [1666832,1211057,4500009,5127861,5627862,6127863,6627864,3114012]),
  (.split 0 1341 (.cycle 1 [1675310,1211057,152563,984399]) (.cycle 6 [1666832,1211057,170044,2115998,2702665,3176956])),
  (.split 0 1341 (.cycle 3 [1211057,152563,984399,1675310]) (.cycle 6 [1666832,1211057,170044,2115998,2702665,3176956])),
  (.cycle 6 [1666832,1211057,152563,2582168,5550383,6127863,6627864,3114012]),
  (.cycle 6 [1666832,1211057,152563,2582168,5550383,6127863,6627864,3114012]),
  (.cycle 6 [500001,469489,1152565,2707467,3176956]),
  (.split 3 2871 (.cycle 3 [2211281,82163,1202179,2711282,637338,1720856]) (.cycle 6 [1673933,2205410,4500009,5127861,5627862,6127863,6627864,3114012])),
  (.cycle 6 [500001,469489,1152565,2707467,3176956]),
  (.split 3 2871 (.cycle 3 [2211281,82163,1202179,2711282,637338,1720856]) (.split 4 3033 (.cycle 6 [1673933,2213903,152908,1152910,2707493,3176956]) (.cycle 6 [3614013,4127859,4627860,2023040,82163,1152565,2707467,3176956]))),
  (.cycle 6 [2172986,1207464,152563,1625241,2705411,3176956]),
  (.cycle 6 [2172986,1207464,152563,1625241,2705411,3176956]),
  (.cycle 6 [2172986,1207464,152563,1625241,2705411,3176956]),
  (.cycle 6 [2172986,1207464,152563,1625241,2705411,3176956]),
  (.cycle 6 [2172986,1207464,152563,2582168,5550383,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1207464,152563,2582168,5550383,6127863,6627864,3114012]),
  (.cycle 6 [2172986,1705409,125238,1152565,2707467,3176956]),
  (.cycle 6 [2172986,1705409,125238,1152565,2707467,3176956]),
  (.cycle 6 [2172986,1705409,125238,1152565,2707467,3176956]),
  (.cycle 6 [2172986,1705409,125238,1152565,2707467,3176956])]
private def grp0 : List (Fin 36) := [0,1,2,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl0 : grp0.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp1 : List (Fin 36) := [4,5,6,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl1 : grp1.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp2 : List (Fin 36) := [8,9,10,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl2 : grp2.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp3 : List (Fin 36) := [12,13,14,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl3 : grp3.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp4 : List (Fin 36) := [16,17,18,19]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl4 : grp4.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp5 : List (Fin 36) := [20,21,22,23]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl5 : grp5.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp6 : List (Fin 36) := [24,25,26,27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl6 : grp6.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp7 : List (Fin 36) := [28,29,30,31]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl7 : grp7.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
private def grp8 : List (Fin 36) := [32,33,34,35]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ctl8 : grp8.all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by decide +kernel
theorem check0_3 : (List.finRange 36).all (fun q => almostFull 3 q || checked (phaseAt q) (rawAt 3) (table0_3[q.val]?.getD .unresolved))=true := by
  have E : List.finRange 36 = grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4 ++ grp5 ++ grp6 ++ grp7 ++ grp8 := by decide +kernel
  simp only [E,List.all_append,ctl0,ctl1,ctl2,ctl3,ctl4,ctl5,ctl6,ctl7,ctl8,Bool.and_self]
theorem close0_3 (q : Fin 36) (non : almostFull 3 q=false) {m θ : Nat→ℝ}
    (P : Pose (rawAt 3) (phaseAt q) m θ) : False := by
  have a := List.all_eq_true.mp check0_3 q (List.mem_finRange q)
  rw [non,Bool.false_or] at a
  exact compact_closed P a
end A023393CompactUniform
#print axioms A023393CompactUniform.close0_3
