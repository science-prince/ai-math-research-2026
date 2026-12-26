import WiderRaw23869Chunks01V4
import WiderRaw23869Chunks02V4
import WiderRaw23869Chunks03V4
import WiderRaw23869Chunks04V4
namespace WiderRaw23869JoinAllAPV4
open WiderRaw23869SharedV4 WiderStrippedRawAPGateV3
theorem ap55_0 : NoAP Q 55 1 0 148 :=
  WiderRaw23869Chunks01V4.c55_0_0
theorem ap55_1 : NoAP Q 55 54 0 148 :=
  WiderRaw23869Chunks01V4.c55_1_0
theorem ap62_0 : NoAP Q 62 1 0 138 :=
  WiderRaw23869Chunks01V4.c62_0_0
theorem ap62_1 : NoAP Q 62 61 0 138 :=
  WiderRaw23869Chunks01V4.c62_1_0
theorem ap77_0 : NoAP Q 77 1 0 219 :=
  WiderRaw23869Chunks01V4.c77_0_0
theorem ap77_1 : NoAP Q 77 76 0 219 :=
  WiderRaw23869Chunks01V4.c77_1_0
theorem ap154_0 : NoAP Q 154 1 0 58 :=
  WiderRaw23869Chunks01V4.c154_0_0
theorem ap154_1 : NoAP Q 154 153 0 58 :=
  WiderRaw23869Chunks01V4.c154_1_0
theorem ap155_0 : NoAP Q 155 1 0 177 :=
  WiderRaw23869Chunks01V4.c155_0_0
theorem ap155_1 : NoAP Q 155 154 0 177 :=
  WiderRaw23869Chunks01V4.c155_1_0
theorem ap217_0 : NoAP Q 217 1 0 182 :=
  WiderRaw23869Chunks01V4.c217_0_0
theorem ap217_1 : NoAP Q 217 216 0 182 :=
  WiderRaw23869Chunks01V4.c217_1_0
theorem ap310_0 : NoAP Q 310 1 0 68 :=
  WiderRaw23869Chunks02V4.c310_0_0
theorem ap310_1 : NoAP Q 310 309 0 68 :=
  WiderRaw23869Chunks02V4.c310_1_0
theorem ap341_0 : NoAP Q 341 1 0 212 :=
  WiderRaw23869Chunks02V4.c341_0_0
theorem ap341_1 : NoAP Q 341 340 0 212 :=
  WiderRaw23869Chunks02V4.c341_1_0
theorem ap385_0 : NoAP Q 385 1 0 178 :=
  WiderRaw23869Chunks02V4.c385_0_0
theorem ap385_1 : NoAP Q 385 384 0 178 :=
  WiderRaw23869Chunks02V4.c385_1_0
theorem ap434_0 : NoAP Q 434 1 0 133 :=
  WiderRaw23869Chunks02V4.c434_0_0
theorem ap434_1 : NoAP Q 434 433 0 133 :=
  WiderRaw23869Chunks02V4.c434_1_0
theorem ap682_0 : NoAP Q 682 1 0 147 :=
  WiderRaw23869Chunks02V4.c682_0_0
theorem ap682_1 : NoAP Q 682 681 0 147 :=
  WiderRaw23869Chunks02V4.c682_1_0
theorem ap770_0 : NoAP Q 770 1 0 87 :=
  WiderRaw23869Chunks02V4.c770_0_0
theorem ap770_1 : NoAP Q 770 769 0 87 :=
  WiderRaw23869Chunks02V4.c770_1_0
theorem ap1085_0 : NoAP Q 1085 1 0 178 :=
  WiderRaw23869Chunks03V4.c1085_0_0
theorem ap1085_1 : NoAP Q 1085 1084 0 178 :=
  WiderRaw23869Chunks03V4.c1085_1_0
theorem ap1705_0 : NoAP Q 1705 1 0 178 :=
  WiderRaw23869Chunks03V4.c1705_0_0
theorem ap1705_1 : NoAP Q 1705 1704 0 178 :=
  WiderRaw23869Chunks03V4.c1705_1_0
theorem ap2170_0 : NoAP Q 2170 1 0 134 :=
  WiderRaw23869Chunks03V4.c2170_0_0
theorem ap2170_1 : NoAP Q 2170 2169 0 134 :=
  WiderRaw23869Chunks03V4.c2170_1_0
theorem ap2387_0 : NoAP Q 2387 1 0 182 :=
  WiderRaw23869Chunks03V4.c2387_0_0
theorem ap2387_1 : NoAP Q 2387 2386 0 182 :=
  WiderRaw23869Chunks03V4.c2387_1_0
theorem ap3410_0 : NoAP Q 3410 1 0 123 :=
  WiderRaw23869Chunks03V4.c3410_0_0
theorem ap3410_1 : NoAP Q 3410 3409 0 123 :=
  WiderRaw23869Chunks03V4.c3410_1_0
theorem ap4774_0 : NoAP Q 4774 1 0 133 :=
  WiderRaw23869Chunks03V4.c4774_0_0
theorem ap4774_1 : NoAP Q 4774 4773 0 133 :=
  WiderRaw23869Chunks03V4.c4774_1_0
theorem ap11935_0 : NoAP Q 11935 1 0 161 :=
  WiderRaw23869Chunks04V4.c11935_0_0
theorem ap11935_1 : NoAP Q 11935 11934 0 161 :=
  WiderRaw23869Chunks04V4.c11935_1_0
theorem ap23870_0 : NoAP Q 23870 1 0 106 :=
  WiderRaw23869Chunks04V4.c23870_0_0
theorem ap23870_1 : NoAP Q 23870 23869 0 106 :=
  WiderRaw23869Chunks04V4.c23870_1_0
theorem phaseCoverage {a : Group} (ha : a∈rows) (hc : 1002<a.boundary) :
    NoAP Q a.rank 1 0 (a.boundary/a.rank+1) ∧
    NoAP Q a.rank (a.rank-1) 0 (a.boundary/a.rank+1) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 1002<g1.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g2.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g5.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g7.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g10.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g11.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g14.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g22.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g31.boundary) hc)
  · exact False.elim ((by decide : ¬ 1002<g35.boundary) hc)
  · exact ⟨ap55_0,ap55_1⟩
  · exact ⟨ap62_0,ap62_1⟩
  · exact False.elim ((by decide : ¬ 1002<g70.boundary) hc)
  · exact ⟨ap77_0,ap77_1⟩
  · exact False.elim ((by decide : ¬ 1002<g110.boundary) hc)
  · exact ⟨ap154_0,ap154_1⟩
  · exact ⟨ap155_0,ap155_1⟩
  · exact ⟨ap217_0,ap217_1⟩
  · exact ⟨ap310_0,ap310_1⟩
  · exact ⟨ap341_0,ap341_1⟩
  · exact ⟨ap385_0,ap385_1⟩
  · exact ⟨ap434_0,ap434_1⟩
  · exact ⟨ap682_0,ap682_1⟩
  · exact ⟨ap770_0,ap770_1⟩
  · exact ⟨ap1085_0,ap1085_1⟩
  · exact ⟨ap1705_0,ap1705_1⟩
  · exact ⟨ap2170_0,ap2170_1⟩
  · exact ⟨ap2387_0,ap2387_1⟩
  · exact ⟨ap3410_0,ap3410_1⟩
  · exact ⟨ap4774_0,ap4774_1⟩
  · exact ⟨ap11935_0,ap11935_1⟩
  · exact ⟨ap23870_0,ap23870_1⟩
#print axioms phaseCoverage
end WiderRaw23869JoinAllAPV4
