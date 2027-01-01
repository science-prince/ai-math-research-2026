import OneWholePhase
namespace CubicPhase2480
open CubicForbiddenGroupBit CubicCompactTail
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def masks11 : Marks := .bits 0x198
theorem maskOK11 : readyCompact 11 masks11=true := by decide +kernel
def mark11 : CheckedMark := ⟨11,masks11,maskOK11⟩
#print axioms maskOK11
def masks29 : Marks := .bits 0x420210a
theorem maskOK29 : readyCompact 29 masks29=true := by decide +kernel
def mark29 : CheckedMark := ⟨29,masks29,maskOK29⟩
#print axioms maskOK29
def masks43 : Marks := .bits 0x21228104404
theorem maskOK43 : readyCompact 43 masks43=true := by decide +kernel
def mark43 : CheckedMark := ⟨43,masks43,maskOK43⟩
#print axioms maskOK43
def masks47 : Marks := .listed [2]
theorem maskOK47 : readyCompact 47 masks47=true := by decide +kernel
def mark47 : CheckedMark := ⟨47,masks47,maskOK47⟩
#print axioms maskOK47
def masks89 : Marks := .listed [38, 53]
theorem maskOK89 : readyCompact 89 masks89=true := by decide +kernel
def mark89 : CheckedMark := ⟨89,masks89,maskOK89⟩
#print axioms maskOK89
def masks97 : Marks := .bits 0x420081000000000800
theorem maskOK97 : readyCompact 97 masks97=true := by decide +kernel
def mark97 : CheckedMark := ⟨97,masks97,maskOK97⟩
#print axioms maskOK97
def masks101 : Marks := .bits 0x400400200000040000
theorem maskOK101 : readyCompact 101 masks101=true := by decide +kernel
def mark101 : CheckedMark := ⟨101,masks101,maskOK101⟩
#print axioms maskOK101
def masks109 : Marks := .bits 0x30008002a08000400400000
theorem maskOK109 : readyCompact 109 masks109=true := by decide +kernel
def mark109 : CheckedMark := ⟨109,masks109,maskOK109⟩
#print axioms maskOK109
def masks113 : Marks := .bits 0x1081400202240300000000180420
theorem maskOK113 : readyCompact 113 masks113=true := by decide +kernel
def mark113 : CheckedMark := ⟨113,masks113,maskOK113⟩
#print axioms maskOK113
def masks131 : Marks := .listed [2, 62]
theorem maskOK131 : readyCompact 131 masks131=true := by decide +kernel
def mark131 : CheckedMark := ⟨131,masks131,maskOK131⟩
#print axioms maskOK131
def masks139 : Marks := .listed [2, 138]
theorem maskOK139 : readyCompact 139 masks139=true := by decide +kernel
def mark139 : CheckedMark := ⟨139,masks139,maskOK139⟩
#print axioms maskOK139
def masks149 : Marks := .listed [106]
theorem maskOK149 : readyCompact 149 masks149=true := by decide +kernel
def mark149 : CheckedMark := ⟨149,masks149,maskOK149⟩
#print axioms maskOK149
def masks151 : Marks := .bits 0x40000000040000200000000000000000000000
theorem maskOK151 : readyCompact 151 masks151=true := by decide +kernel
def mark151 : CheckedMark := ⟨151,masks151,maskOK151⟩
#print axioms maskOK151
def masks157 : Marks := .listed [119, 122]
theorem maskOK157 : readyCompact 157 masks157=true := by decide +kernel
def mark157 : CheckedMark := ⟨157,masks157,maskOK157⟩
#print axioms maskOK157
def masks163 : Marks := .bits 0x40000000200000000000000000000404010000000
theorem maskOK163 : readyCompact 163 masks163=true := by decide +kernel
def mark163 : CheckedMark := ⟨163,masks163,maskOK163⟩
#print axioms maskOK163
def masks193 : Marks := .listed [39, 62]
theorem maskOK193 : readyCompact 193 masks193=true := by decide +kernel
def mark193 : CheckedMark := ⟨193,masks193,maskOK193⟩
#print axioms maskOK193
def masks197 : Marks := .bits 0x800000000000008004
theorem maskOK197 : readyCompact 197 masks197=true := by decide +kernel
def mark197 : CheckedMark := ⟨197,masks197,maskOK197⟩
#print axioms maskOK197
def masks199 : Marks := .listed [138]
theorem maskOK199 : readyCompact 199 masks199=true := by decide +kernel
def mark199 : CheckedMark := ⟨199,masks199,maskOK199⟩
#print axioms maskOK199
def masks257 : Marks := .bits 0x14000000000000000000000000000000000000000000000000000000000020000
theorem maskOK257 : readyCompact 257 masks257=true := by decide +kernel
def mark257 : CheckedMark := ⟨257,masks257,maskOK257⟩
#print axioms maskOK257
def masks271 : Marks := .bits 0x20000000080000000002000010000800000000000000000040000000000400000000
theorem maskOK271 : readyCompact 271 masks271=true := by decide +kernel
def mark271 : CheckedMark := ⟨271,masks271,maskOK271⟩
#print axioms maskOK271
def masks281 : Marks := .bits 0x80000000000000000000001000000000000000000000040040000000000008000000
theorem maskOK281 : readyCompact 281 masks281=true := by decide +kernel
def mark281 : CheckedMark := ⟨281,masks281,maskOK281⟩
#print axioms maskOK281
def masks313 : Marks := .listed [126]
theorem maskOK313 : readyCompact 313 masks313=true := by decide +kernel
def mark313 : CheckedMark := ⟨313,masks313,maskOK313⟩
#print axioms maskOK313
def masks337 : Marks := .bits 0x4000000000000000000000000000000000000000002020000000000000000000000000000000000000
theorem maskOK337 : readyCompact 337 masks337=true := by decide +kernel
def mark337 : CheckedMark := ⟨337,masks337,maskOK337⟩
#print axioms maskOK337
def masks353 : Marks := .listed [303, 305]
theorem maskOK353 : readyCompact 353 masks353=true := by decide +kernel
def mark353 : CheckedMark := ⟨353,masks353,maskOK353⟩
#print axioms maskOK353
def masks379 : Marks := .bits 0x100000000800000000001000000000000200000000000000000000000000000000000000080000000000000
theorem maskOK379 : readyCompact 379 masks379=true := by decide +kernel
def mark379 : CheckedMark := ⟨379,masks379,maskOK379⟩
#print axioms maskOK379
def masks401 : Marks := .listed [180]
theorem maskOK401 : readyCompact 401 masks401=true := by decide +kernel
def mark401 : CheckedMark := ⟨401,masks401,maskOK401⟩
#print axioms maskOK401
def masks433 : Marks := .listed [374]
theorem maskOK433 : readyCompact 433 masks433=true := by decide +kernel
def mark433 : CheckedMark := ⟨433,masks433,maskOK433⟩
#print axioms maskOK433
def masks449 : Marks := .listed [14]
theorem maskOK449 : readyCompact 449 masks449=true := by decide +kernel
def mark449 : CheckedMark := ⟨449,masks449,maskOK449⟩
#print axioms maskOK449
def masks457 : Marks := .listed [272]
theorem maskOK457 : readyCompact 457 masks457=true := by decide +kernel
def mark457 : CheckedMark := ⟨457,masks457,maskOK457⟩
#print axioms maskOK457
def masks461 : Marks := .listed [76]
theorem maskOK461 : readyCompact 461 masks461=true := by decide +kernel
def mark461 : CheckedMark := ⟨461,masks461,maskOK461⟩
#print axioms maskOK461
def masks491 : Marks := .listed [33, 108]
theorem maskOK491 : readyCompact 491 masks491=true := by decide +kernel
def mark491 : CheckedMark := ⟨491,masks491,maskOK491⟩
#print axioms maskOK491
def masks541 : Marks := .listed [26, 314]
theorem maskOK541 : readyCompact 541 masks541=true := by decide +kernel
def mark541 : CheckedMark := ⟨541,masks541,maskOK541⟩
#print axioms maskOK541
def masks601 : Marks := .listed [2]
theorem maskOK601 : readyCompact 601 masks601=true := by decide +kernel
def mark601 : CheckedMark := ⟨601,masks601,maskOK601⟩
#print axioms maskOK601
def masks673 : Marks := .listed [519]
theorem maskOK673 : readyCompact 673 masks673=true := by decide +kernel
def mark673 : CheckedMark := ⟨673,masks673,maskOK673⟩
#print axioms maskOK673
def masks821 : Marks := .listed [296]
theorem maskOK821 : readyCompact 821 masks821=true := by decide +kernel
def mark821 : CheckedMark := ⟨821,masks821,maskOK821⟩
#print axioms maskOK821
def masks853 : Marks := .listed [2]
theorem maskOK853 : readyCompact 853 masks853=true := by decide +kernel
def mark853 : CheckedMark := ⟨853,masks853,maskOK853⟩
#print axioms maskOK853
def masks1009 : Marks := .bits 0x1000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000
theorem maskOK1009 : readyCompact 1009 masks1009=true := by decide +kernel
def mark1009 : CheckedMark := ⟨1009,masks1009,maskOK1009⟩
#print axioms maskOK1009
def masks1801 : Marks := .listed [198]
theorem maskOK1801 : readyCompact 1801 masks1801=true := by decide +kernel
def mark1801 : CheckedMark := ⟨1801,masks1801,maskOK1801⟩
#print axioms maskOK1801
def marks2480 : Array CheckedMark := #[mark11,mark29,mark43,mark47,mark89,mark97,mark101,mark109,mark113,mark131,mark139,mark149,mark151,mark157,mark163,mark193,mark197,mark199,mark257,mark271,mark281,mark313,mark337,mark353,mark379,mark401,mark433,mark449,mark457,mark461,mark491,mark541,mark601,mark673,mark821,mark853,mark1009,mark1801]
end CubicPhase2480
