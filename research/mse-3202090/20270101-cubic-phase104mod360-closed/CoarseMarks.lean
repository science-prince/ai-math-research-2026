import Frobenius
import CompactTail
namespace CubicPhase104mod360
open CubicFrobenius CubicForbiddenGroupBit CubicCompactTail
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def residueList29 : List Nat := [1, 3, 8, 10, 13, 16, 19, 21, 26, 28]
theorem maskOK29 : readyCompact 29 (.listed residueList29)=true :=
  ready_by_resultant 29 residueList29 (by norm_num) (by decide +kernel)
def mark29 : CheckedMark := ⟨29,.listed residueList29,maskOK29⟩
#print axioms maskOK29
def residueList43 : List Nat := [2, 7, 10, 14, 15, 20, 23, 27, 28, 29, 33, 36, 41]
theorem maskOK43 : readyCompact 43 (.listed residueList43)=true :=
  ready_by_resultant 43 residueList43 (by norm_num) (by decide +kernel)
def mark43 : CheckedMark := ⟨43,.listed residueList43,maskOK43⟩
#print axioms maskOK43
def residueList47 : List Nat := [2]
theorem maskOK47 : readyCompact 47 (.listed residueList47)=true :=
  ready_by_resultant 47 residueList47 (by norm_num) (by decide +kernel)
def mark47 : CheckedMark := ⟨47,.listed residueList47,maskOK47⟩
#print axioms maskOK47
def residueList71 : List Nat := [2, 14, 21, 25, 30, 31, 35, 41, 46, 50, 53, 62, 69, 70]
theorem maskOK71 : readyCompact 71 (.listed residueList71)=true :=
  ready_by_resultant 71 residueList71 (by norm_num) (by decide +kernel)
def mark71 : CheckedMark := ⟨71,.listed residueList71,maskOK71⟩
#print axioms maskOK71
def residueList89 : List Nat := [38, 53]
theorem maskOK89 : readyCompact 89 (.listed residueList89)=true :=
  ready_by_resultant 89 residueList89 (by norm_num) (by decide +kernel)
def mark89 : CheckedMark := ⟨89,.listed residueList89,maskOK89⟩
#print axioms maskOK89
def residueList101 : List Nat := [11, 26, 30, 43, 75, 90]
theorem maskOK101 : readyCompact 101 (.listed residueList101)=true :=
  ready_by_resultant 101 residueList101 (by norm_num) (by decide +kernel)
def mark101 : CheckedMark := ⟨101,.listed residueList101,maskOK101⟩
#print axioms maskOK101
def residueList113 : List Nat := [5, 10, 17, 19, 20, 22, 23, 44, 46, 55, 56, 58, 66, 73, 91, 93, 96, 103]
theorem maskOK113 : readyCompact 113 (.listed residueList113)=true :=
  ready_by_resultant 113 residueList113 (by norm_num) (by decide +kernel)
def mark113 : CheckedMark := ⟨113,.listed residueList113,maskOK113⟩
#print axioms maskOK113
def residueList127 : List Nat := [1, 9, 15, 22, 34, 35, 36, 51, 53, 55, 56, 66, 68, 72, 74, 117, 126]
theorem maskOK127 : readyCompact 127 (.listed residueList127)=true :=
  ready_by_resultant 127 residueList127 (by norm_num) (by decide +kernel)
def mark127 : CheckedMark := ⟨127,.listed residueList127,maskOK127⟩
#print axioms maskOK127
def residueList131 : List Nat := [2, 119]
theorem maskOK131 : readyCompact 131 (.listed residueList131)=true :=
  ready_by_resultant 131 residueList131 (by norm_num) (by decide +kernel)
def mark131 : CheckedMark := ⟨131,.listed residueList131,maskOK131⟩
#print axioms maskOK131
def residueList137 : List Nat := [11, 38, 128]
theorem maskOK137 : readyCompact 137 (.listed residueList137)=true :=
  ready_by_resultant 137 residueList137 (by norm_num) (by decide +kernel)
def mark137 : CheckedMark := ⟨137,.listed residueList137,maskOK137⟩
#print axioms maskOK137
def residueList139 : List Nat := [2, 138]
theorem maskOK139 : readyCompact 139 (.listed residueList139)=true :=
  ready_by_resultant 139 residueList139 (by norm_num) (by decide +kernel)
def mark139 : CheckedMark := ⟨139,.listed residueList139,maskOK139⟩
#print axioms maskOK139
def residueList149 : List Nat := [106]
theorem maskOK149 : readyCompact 149 (.listed residueList149)=true :=
  ready_by_resultant 149 residueList149 (by norm_num) (by decide +kernel)
def mark149 : CheckedMark := ⟨149,.listed residueList149,maskOK149⟩
#print axioms maskOK149
def residueList151 : List Nat := [2, 5, 11, 65, 86, 101, 123, 140, 146, 150]
theorem maskOK151 : readyCompact 151 (.listed residueList151)=true :=
  ready_by_resultant 151 residueList151 (by norm_num) (by decide +kernel)
def mark151 : CheckedMark := ⟨151,.listed residueList151,maskOK151⟩
#print axioms maskOK151
def residueList157 : List Nat := [119, 122]
theorem maskOK157 : readyCompact 157 (.listed residueList157)=true :=
  ready_by_resultant 157 residueList157 (by norm_num) (by decide +kernel)
def mark157 : CheckedMark := ⟨157,.listed residueList157,maskOK157⟩
#print axioms maskOK157
def residueList163 : List Nat := [1, 17, 28, 38, 46, 70, 91, 117, 129, 130, 138, 162]
theorem maskOK163 : readyCompact 163 (.listed residueList163)=true :=
  ready_by_resultant 163 residueList163 (by norm_num) (by decide +kernel)
def mark163 : CheckedMark := ⟨163,.listed residueList163,maskOK163⟩
#print axioms maskOK163
def residueList173 : List Nat := [81, 94]
theorem maskOK173 : readyCompact 173 (.listed residueList173)=true :=
  ready_by_resultant 173 residueList173 (by norm_num) (by decide +kernel)
def mark173 : CheckedMark := ⟨173,.listed residueList173,maskOK173⟩
#print axioms maskOK173
def residueList179 : List Nat := [2]
theorem maskOK179 : readyCompact 179 (.listed residueList179)=true :=
  ready_by_resultant 179 residueList179 (by norm_num) (by decide +kernel)
def mark179 : CheckedMark := ⟨179,.listed residueList179,maskOK179⟩
#print axioms maskOK179
def residueList191 : List Nat := [10, 181]
theorem maskOK191 : readyCompact 191 (.listed residueList191)=true :=
  ready_by_resultant 191 residueList191 (by norm_num) (by decide +kernel)
def mark191 : CheckedMark := ⟨191,.listed residueList191,maskOK191⟩
#print axioms maskOK191
def residueList193 : List Nat := [10, 39, 59, 62, 82, 92, 131, 154, 157, 192]
theorem maskOK193 : readyCompact 193 (.listed residueList193)=true :=
  ready_by_resultant 193 residueList193 (by norm_num) (by decide +kernel)
def mark193 : CheckedMark := ⟨193,.listed residueList193,maskOK193⟩
#print axioms maskOK193
def residueList197 : List Nat := [2, 15, 63]
theorem maskOK197 : readyCompact 197 (.listed residueList197)=true :=
  ready_by_resultant 197 residueList197 (by norm_num) (by decide +kernel)
def mark197 : CheckedMark := ⟨197,.listed residueList197,maskOK197⟩
#print axioms maskOK197
def residueList199 : List Nat := [39, 77, 135, 138, 184, 186]
theorem maskOK199 : readyCompact 199 (.listed residueList199)=true :=
  ready_by_resultant 199 residueList199 (by norm_num) (by decide +kernel)
def mark199 : CheckedMark := ⟨199,.listed residueList199,maskOK199⟩
#print axioms maskOK199
def residueList211 : List Nat := [2, 3, 23, 32, 35, 40, 42, 67, 78, 93, 101, 127, 133, 141, 144, 150, 158, 161, 169, 172, 179, 208]
theorem maskOK211 : readyCompact 211 (.listed residueList211)=true :=
  ready_by_resultant 211 residueList211 (by norm_num) (by decide +kernel)
def mark211 : CheckedMark := ⟨211,.listed residueList211,maskOK211⟩
#print axioms maskOK211
def residueList223 : List Nat := [2]
theorem maskOK223 : readyCompact 223 (.listed residueList223)=true :=
  ready_by_resultant 223 residueList223 (by norm_num) (by decide +kernel)
def mark223 : CheckedMark := ⟨223,.listed residueList223,maskOK223⟩
#print axioms maskOK223
def residueList229 : List Nat := [2, 5, 40, 108, 189]
theorem maskOK229 : readyCompact 229 (.listed residueList229)=true :=
  ready_by_resultant 229 residueList229 (by norm_num) (by decide +kernel)
def mark229 : CheckedMark := ⟨229,.listed residueList229,maskOK229⟩
#print axioms maskOK229
def residueList233 : List Nat := [13]
theorem maskOK233 : readyCompact 233 (.listed residueList233)=true :=
  ready_by_resultant 233 residueList233 (by norm_num) (by decide +kernel)
def mark233 : CheckedMark := ⟨233,.listed residueList233,maskOK233⟩
#print axioms maskOK233
def residueList239 : List Nat := [2]
theorem maskOK239 : readyCompact 239 (.listed residueList239)=true :=
  ready_by_resultant 239 residueList239 (by norm_num) (by decide +kernel)
def mark239 : CheckedMark := ⟨239,.listed residueList239,maskOK239⟩
#print axioms maskOK239
def residueList251 : List Nat := [70, 117]
theorem maskOK251 : readyCompact 251 (.listed residueList251)=true :=
  ready_by_resultant 251 residueList251 (by norm_num) (by decide +kernel)
def mark251 : CheckedMark := ⟨251,.listed residueList251,maskOK251⟩
#print axioms maskOK251
def residueList257 : List Nat := [1, 2, 3, 5, 17, 254]
theorem maskOK257 : readyCompact 257 (.listed residueList257)=true :=
  ready_by_resultant 257 residueList257 (by norm_num) (by decide +kernel)
def mark257 : CheckedMark := ⟨257,.listed residueList257,maskOK257⟩
#print axioms maskOK257
def residueList277 : List Nat := [61, 211, 276]
theorem maskOK277 : readyCompact 277 (.listed residueList277)=true :=
  ready_by_resultant 277 residueList277 (by norm_num) (by decide +kernel)
def mark277 : CheckedMark := ⟨277,.listed residueList277,maskOK277⟩
#print axioms maskOK277
def residueList281 : List Nat := [5, 18, 53, 63, 90, 160, 165, 177, 178, 183, 193, 218, 237, 263]
theorem maskOK281 : readyCompact 281 (.listed residueList281)=true :=
  ready_by_resultant 281 residueList281 (by norm_num) (by decide +kernel)
def mark281 : CheckedMark := ⟨281,.listed residueList281,maskOK281⟩
#print axioms maskOK281
def residueList283 : List Nat := [89, 194]
theorem maskOK283 : readyCompact 283 (.listed residueList283)=true :=
  ready_by_resultant 283 residueList283 (by norm_num) (by decide +kernel)
def mark283 : CheckedMark := ⟨283,.listed residueList283,maskOK283⟩
#print axioms maskOK283
def residueList293 : List Nat := [2]
theorem maskOK293 : readyCompact 293 (.listed residueList293)=true :=
  ready_by_resultant 293 residueList293 (by norm_num) (by decide +kernel)
def mark293 : CheckedMark := ⟨293,.listed residueList293,maskOK293⟩
#print axioms maskOK293
def residueList307 : List Nat := [7, 79, 146]
theorem maskOK307 : readyCompact 307 (.listed residueList307)=true :=
  ready_by_resultant 307 residueList307 (by norm_num) (by decide +kernel)
def mark307 : CheckedMark := ⟨307,.listed residueList307,maskOK307⟩
#print axioms maskOK307
def residueList311 : List Nat := [131, 180, 252]
theorem maskOK311 : readyCompact 311 (.listed residueList311)=true :=
  ready_by_resultant 311 residueList311 (by norm_num) (by decide +kernel)
def mark311 : CheckedMark := ⟨311,.listed residueList311,maskOK311⟩
#print axioms maskOK311
def residueList313 : List Nat := [2, 126, 127, 171, 197, 266, 268]
theorem maskOK313 : readyCompact 313 (.listed residueList313)=true :=
  ready_by_resultant 313 residueList313 (by norm_num) (by decide +kernel)
def mark313 : CheckedMark := ⟨313,.listed residueList313,maskOK313⟩
#print axioms maskOK313
def residueList337 : List Nat := [5, 25, 64, 80, 84, 109, 112, 143, 149, 154, 165, 172, 181, 184, 188, 193, 194, 232, 257, 273, 284, 299]
theorem maskOK337 : readyCompact 337 (.listed residueList337)=true :=
  ready_by_resultant 337 residueList337 (by norm_num) (by decide +kernel)
def mark337 : CheckedMark := ⟨337,.listed residueList337,maskOK337⟩
#print axioms maskOK337
def residueList347 : List Nat := [2]
theorem maskOK347 : readyCompact 347 (.listed residueList347)=true :=
  ready_by_resultant 347 residueList347 (by norm_num) (by decide +kernel)
def mark347 : CheckedMark := ⟨347,.listed residueList347,maskOK347⟩
#print axioms maskOK347
def residueList349 : List Nat := [66, 98, 214, 245, 348]
theorem maskOK349 : readyCompact 349 (.listed residueList349)=true :=
  ready_by_resultant 349 residueList349 (by norm_num) (by decide +kernel)
def mark349 : CheckedMark := ⟨349,.listed residueList349,maskOK349⟩
#print axioms maskOK349
def residueList353 : List Nat := [99, 101, 117, 238, 252, 254]
theorem maskOK353 : readyCompact 353 (.listed residueList353)=true :=
  ready_by_resultant 353 residueList353 (by norm_num) (by decide +kernel)
def mark353 : CheckedMark := ⟨353,.listed residueList353,maskOK353⟩
#print axioms maskOK353
def residueList373 : List Nat := [84, 270]
theorem maskOK373 : readyCompact 373 (.listed residueList373)=true :=
  ready_by_resultant 373 residueList373 (by norm_num) (by decide +kernel)
def mark373 : CheckedMark := ⟨373,.listed residueList373,maskOK373⟩
#print axioms maskOK373
def residueList379 : List Nat := [20, 35, 44, 59, 74, 155, 229, 305, 306, 347, 370]
theorem maskOK379 : readyCompact 379 (.listed residueList379)=true :=
  ready_by_resultant 379 residueList379 (by norm_num) (by decide +kernel)
def mark379 : CheckedMark := ⟨379,.listed residueList379,maskOK379⟩
#print axioms maskOK379
def residueList397 : List Nat := [55, 69, 99, 100, 122, 232, 272, 328, 370, 389]
theorem maskOK397 : readyCompact 397 (.listed residueList397)=true :=
  ready_by_resultant 397 residueList397 (by norm_num) (by decide +kernel)
def mark397 : CheckedMark := ⟨397,.listed residueList397,maskOK397⟩
#print axioms maskOK397
def residueList401 : List Nat := [15, 50, 250, 254, 258, 278, 285, 304, 332, 353, 357, 368]
theorem maskOK401 : readyCompact 401 (.listed residueList401)=true :=
  ready_by_resultant 401 residueList401 (by norm_num) (by decide +kernel)
def mark401 : CheckedMark := ⟨401,.listed residueList401,maskOK401⟩
#print axioms maskOK401
def residueList409 : List Nat := [138, 144, 163, 267, 344]
theorem maskOK409 : readyCompact 409 (.listed residueList409)=true :=
  ready_by_resultant 409 residueList409 (by norm_num) (by decide +kernel)
def mark409 : CheckedMark := ⟨409,.listed residueList409,maskOK409⟩
#print axioms maskOK409
def residueList419 : List Nat := [2]
theorem maskOK419 : readyCompact 419 (.listed residueList419)=true :=
  ready_by_resultant 419 residueList419 (by norm_num) (by decide +kernel)
def mark419 : CheckedMark := ⟨419,.listed residueList419,maskOK419⟩
#print axioms maskOK419
def residueList421 : List Nat := [41, 67, 107, 229, 239, 264, 294, 383]
theorem maskOK421 : readyCompact 421 (.listed residueList421)=true :=
  ready_by_resultant 421 residueList421 (by norm_num) (by decide +kernel)
def mark421 : CheckedMark := ⟨421,.listed residueList421,maskOK421⟩
#print axioms maskOK421
def residueList433 : List Nat := [2, 13, 25, 32, 40, 47, 54, 68, 83, 100, 108, 139, 148, 178, 180, 209, 213, 216, 240, 255, 288, 292, 293, 315, 324, 332, 361, 383, 384, 402]
theorem maskOK433 : readyCompact 433 (.listed residueList433)=true :=
  ready_by_resultant 433 residueList433 (by norm_num) (by decide +kernel)
def mark433 : CheckedMark := ⟨433,.listed residueList433,maskOK433⟩
#print axioms maskOK433
def residueList439 : List Nat := [438]
theorem maskOK439 : readyCompact 439 (.listed residueList439)=true :=
  ready_by_resultant 439 residueList439 (by norm_num) (by decide +kernel)
def mark439 : CheckedMark := ⟨439,.listed residueList439,maskOK439⟩
#print axioms maskOK439
def residueList449 : List Nat := [123]
theorem maskOK449 : readyCompact 449 (.listed residueList449)=true :=
  ready_by_resultant 449 residueList449 (by norm_num) (by decide +kernel)
def mark449 : CheckedMark := ⟨449,.listed residueList449,maskOK449⟩
#print axioms maskOK449
def residueList457 : List Nat := [208]
theorem maskOK457 : readyCompact 457 (.listed residueList457)=true :=
  ready_by_resultant 457 residueList457 (by norm_num) (by decide +kernel)
def mark457 : CheckedMark := ⟨457,.listed residueList457,maskOK457⟩
#print axioms maskOK457
def residueList461 : List Nat := [254, 260, 439]
theorem maskOK461 : readyCompact 461 (.listed residueList461)=true :=
  ready_by_resultant 461 residueList461 (by norm_num) (by decide +kernel)
def mark461 : CheckedMark := ⟨461,.listed residueList461,maskOK461⟩
#print axioms maskOK461
def residueList479 : List Nat := [2]
theorem maskOK479 : readyCompact 479 (.listed residueList479)=true :=
  ready_by_resultant 479 residueList479 (by norm_num) (by decide +kernel)
def mark479 : CheckedMark := ⟨479,.listed residueList479,maskOK479⟩
#print axioms maskOK479
def residueList487 : List Nat := [166, 280, 407, 430, 486]
theorem maskOK487 : readyCompact 487 (.listed residueList487)=true :=
  ready_by_resultant 487 residueList487 (by norm_num) (by decide +kernel)
def mark487 : CheckedMark := ⟨487,.listed residueList487,maskOK487⟩
#print axioms maskOK487
def residueList491 : List Nat := [215, 417]
theorem maskOK491 : readyCompact 491 (.listed residueList491)=true :=
  ready_by_resultant 491 residueList491 (by norm_num) (by decide +kernel)
def mark491 : CheckedMark := ⟨491,.listed residueList491,maskOK491⟩
#print axioms maskOK491
def residueList499 : List Nat := [498]
theorem maskOK499 : readyCompact 499 (.listed residueList499)=true :=
  ready_by_resultant 499 residueList499 (by norm_num) (by decide +kernel)
def mark499 : CheckedMark := ⟨499,.listed residueList499,maskOK499⟩
#print axioms maskOK499
def residueList521 : List Nat := [224, 237, 325, 410]
theorem maskOK521 : readyCompact 521 (.listed residueList521)=true :=
  ready_by_resultant 521 residueList521 (by norm_num) (by decide +kernel)
def mark521 : CheckedMark := ⟨521,.listed residueList521,maskOK521⟩
#print axioms maskOK521
def residueList523 : List Nat := [193, 236, 267]
theorem maskOK523 : readyCompact 523 (.listed residueList523)=true :=
  ready_by_resultant 523 residueList523 (by norm_num) (by decide +kernel)
def mark523 : CheckedMark := ⟨523,.listed residueList523,maskOK523⟩
#print axioms maskOK523
def residueList557 : List Nat := [2]
theorem maskOK557 : readyCompact 557 (.listed residueList557)=true :=
  ready_by_resultant 557 residueList557 (by norm_num) (by decide +kernel)
def mark557 : CheckedMark := ⟨557,.listed residueList557,maskOK557⟩
#print axioms maskOK557
def residueList569 : List Nat := [2]
theorem maskOK569 : readyCompact 569 (.listed residueList569)=true :=
  ready_by_resultant 569 residueList569 (by norm_num) (by decide +kernel)
def mark569 : CheckedMark := ⟨569,.listed residueList569,maskOK569⟩
#print axioms maskOK569
def residueList571 : List Nat := [122, 262]
theorem maskOK571 : readyCompact 571 (.listed residueList571)=true :=
  ready_by_resultant 571 residueList571 (by norm_num) (by decide +kernel)
def mark571 : CheckedMark := ⟨571,.listed residueList571,maskOK571⟩
#print axioms maskOK571
def residueList577 : List Nat := [25, 45, 52, 69, 107, 128, 131, 134, 181, 193, 268, 289, 292, 384, 431, 443, 449, 508, 511, 513]
theorem maskOK577 : readyCompact 577 (.listed residueList577)=true :=
  ready_by_resultant 577 residueList577 (by norm_num) (by decide +kernel)
def mark577 : CheckedMark := ⟨577,.listed residueList577,maskOK577⟩
#print axioms maskOK577
def residueList593 : List Nat := [393]
theorem maskOK593 : readyCompact 593 (.listed residueList593)=true :=
  ready_by_resultant 593 residueList593 (by norm_num) (by decide +kernel)
def mark593 : CheckedMark := ⟨593,.listed residueList593,maskOK593⟩
#print axioms maskOK593
def residueList607 : List Nat := [186]
theorem maskOK607 : readyCompact 607 (.listed residueList607)=true :=
  ready_by_resultant 607 residueList607 (by norm_num) (by decide +kernel)
def mark607 : CheckedMark := ⟨607,.listed residueList607,maskOK607⟩
#print axioms maskOK607
def residueList613 : List Nat := [156, 339]
theorem maskOK613 : readyCompact 613 (.listed residueList613)=true :=
  ready_by_resultant 613 residueList613 (by norm_num) (by decide +kernel)
def mark613 : CheckedMark := ⟨613,.listed residueList613,maskOK613⟩
#print axioms maskOK613
def residueList617 : List Nat := [424]
theorem maskOK617 : readyCompact 617 (.listed residueList617)=true :=
  ready_by_resultant 617 residueList617 (by norm_num) (by decide +kernel)
def mark617 : CheckedMark := ⟨617,.listed residueList617,maskOK617⟩
#print axioms maskOK617
def residueList631 : List Nat := [323, 403]
theorem maskOK631 : readyCompact 631 (.listed residueList631)=true :=
  ready_by_resultant 631 residueList631 (by norm_num) (by decide +kernel)
def mark631 : CheckedMark := ⟨631,.listed residueList631,maskOK631⟩
#print axioms maskOK631
def residueList641 : List Nat := [69, 197, 214]
theorem maskOK641 : readyCompact 641 (.listed residueList641)=true :=
  ready_by_resultant 641 residueList641 (by norm_num) (by decide +kernel)
def mark641 : CheckedMark := ⟨641,.listed residueList641,maskOK641⟩
#print axioms maskOK641
def residueList673 : List Nat := [2, 82, 585, 592, 616]
theorem maskOK673 : readyCompact 673 (.listed residueList673)=true :=
  ready_by_resultant 673 residueList673 (by norm_num) (by decide +kernel)
def mark673 : CheckedMark := ⟨673,.listed residueList673,maskOK673⟩
#print axioms maskOK673
def residueList677 : List Nat := [27]
theorem maskOK677 : readyCompact 677 (.listed residueList677)=true :=
  ready_by_resultant 677 residueList677 (by norm_num) (by decide +kernel)
def mark677 : CheckedMark := ⟨677,.listed residueList677,maskOK677⟩
#print axioms maskOK677
def residueList691 : List Nat := [641]
theorem maskOK691 : readyCompact 691 (.listed residueList691)=true :=
  ready_by_resultant 691 residueList691 (by norm_num) (by decide +kernel)
def mark691 : CheckedMark := ⟨691,.listed residueList691,maskOK691⟩
#print axioms maskOK691
def residueList701 : List Nat := [26, 154, 248]
theorem maskOK701 : readyCompact 701 (.listed residueList701)=true :=
  ready_by_resultant 701 residueList701 (by norm_num) (by decide +kernel)
def mark701 : CheckedMark := ⟨701,.listed residueList701,maskOK701⟩
#print axioms maskOK701
def residueList733 : List Nat := [2]
theorem maskOK733 : readyCompact 733 (.listed residueList733)=true :=
  ready_by_resultant 733 residueList733 (by norm_num) (by decide +kernel)
def mark733 : CheckedMark := ⟨733,.listed residueList733,maskOK733⟩
#print axioms maskOK733
def residueList739 : List Nat := [598]
theorem maskOK739 : readyCompact 739 (.listed residueList739)=true :=
  ready_by_resultant 739 residueList739 (by norm_num) (by decide +kernel)
def mark739 : CheckedMark := ⟨739,.listed residueList739,maskOK739⟩
#print axioms maskOK739
def residueList751 : List Nat := [205]
theorem maskOK751 : readyCompact 751 (.listed residueList751)=true :=
  ready_by_resultant 751 residueList751 (by norm_num) (by decide +kernel)
def mark751 : CheckedMark := ⟨751,.listed residueList751,maskOK751⟩
#print axioms maskOK751
def residueList757 : List Nat := [164, 424, 430, 619, 631]
theorem maskOK757 : readyCompact 757 (.listed residueList757)=true :=
  ready_by_resultant 757 residueList757 (by norm_num) (by decide +kernel)
def mark757 : CheckedMark := ⟨757,.listed residueList757,maskOK757⟩
#print axioms maskOK757
def residueList761 : List Nat := [40, 446]
theorem maskOK761 : readyCompact 761 (.listed residueList761)=true :=
  ready_by_resultant 761 residueList761 (by norm_num) (by decide +kernel)
def mark761 : CheckedMark := ⟨761,.listed residueList761,maskOK761⟩
#print axioms maskOK761
def residueList769 : List Nat := [196, 389, 441, 546, 595]
theorem maskOK769 : readyCompact 769 (.listed residueList769)=true :=
  ready_by_resultant 769 residueList769 (by norm_num) (by decide +kernel)
def mark769 : CheckedMark := ⟨769,.listed residueList769,maskOK769⟩
#print axioms maskOK769
def residueList809 : List Nat := [571]
theorem maskOK809 : readyCompact 809 (.listed residueList809)=true :=
  ready_by_resultant 809 residueList809 (by norm_num) (by decide +kernel)
def mark809 : CheckedMark := ⟨809,.listed residueList809,maskOK809⟩
#print axioms maskOK809
def residueList811 : List Nat := [28, 151, 327, 382, 426, 649, 713, 726, 776, 783]
theorem maskOK811 : readyCompact 811 (.listed residueList811)=true :=
  ready_by_resultant 811 residueList811 (by norm_num) (by decide +kernel)
def mark811 : CheckedMark := ⟨811,.listed residueList811,maskOK811⟩
#print axioms maskOK811
def residueList821 : List Nat := [2, 332, 711]
theorem maskOK821 : readyCompact 821 (.listed residueList821)=true :=
  ready_by_resultant 821 residueList821 (by norm_num) (by decide +kernel)
def mark821 : CheckedMark := ⟨821,.listed residueList821,maskOK821⟩
#print axioms maskOK821
def residueList829 : List Nat := [237, 251, 448]
theorem maskOK829 : readyCompact 829 (.listed residueList829)=true :=
  ready_by_resultant 829 residueList829 (by norm_num) (by decide +kernel)
def mark829 : CheckedMark := ⟨829,.listed residueList829,maskOK829⟩
#print axioms maskOK829
def residueList859 : List Nat := [858]
theorem maskOK859 : readyCompact 859 (.listed residueList859)=true :=
  ready_by_resultant 859 residueList859 (by norm_num) (by decide +kernel)
def mark859 : CheckedMark := ⟨859,.listed residueList859,maskOK859⟩
#print axioms maskOK859
def residueList863 : List Nat := [2]
theorem maskOK863 : readyCompact 863 (.listed residueList863)=true :=
  ready_by_resultant 863 residueList863 (by norm_num) (by decide +kernel)
def mark863 : CheckedMark := ⟨863,.listed residueList863,maskOK863⟩
#print axioms maskOK863
def residueList877 : List Nat := [312]
theorem maskOK877 : readyCompact 877 (.listed residueList877)=true :=
  ready_by_resultant 877 residueList877 (by norm_num) (by decide +kernel)
def mark877 : CheckedMark := ⟨877,.listed residueList877,maskOK877⟩
#print axioms maskOK877
def residueList881 : List Nat := [178, 288, 554, 762, 860]
theorem maskOK881 : readyCompact 881 (.listed residueList881)=true :=
  ready_by_resultant 881 residueList881 (by norm_num) (by decide +kernel)
def mark881 : CheckedMark := ⟨881,.listed residueList881,maskOK881⟩
#print axioms maskOK881
def residueList883 : List Nat := [2, 44]
theorem maskOK883 : readyCompact 883 (.listed residueList883)=true :=
  ready_by_resultant 883 residueList883 (by norm_num) (by decide +kernel)
def mark883 : CheckedMark := ⟨883,.listed residueList883,maskOK883⟩
#print axioms maskOK883
def residueList911 : List Nat := [343, 843]
theorem maskOK911 : readyCompact 911 (.listed residueList911)=true :=
  ready_by_resultant 911 residueList911 (by norm_num) (by decide +kernel)
def mark911 : CheckedMark := ⟨911,.listed residueList911,maskOK911⟩
#print axioms maskOK911
def residueList919 : List Nat := [105]
theorem maskOK919 : readyCompact 919 (.listed residueList919)=true :=
  ready_by_resultant 919 residueList919 (by norm_num) (by decide +kernel)
def mark919 : CheckedMark := ⟨919,.listed residueList919,maskOK919⟩
#print axioms maskOK919
def residueList937 : List Nat := [10, 432, 514, 582]
theorem maskOK937 : readyCompact 937 (.listed residueList937)=true :=
  ready_by_resultant 937 residueList937 (by norm_num) (by decide +kernel)
def mark937 : CheckedMark := ⟨937,.listed residueList937,maskOK937⟩
#print axioms maskOK937
def residueList941 : List Nat := [98]
theorem maskOK941 : readyCompact 941 (.listed residueList941)=true :=
  ready_by_resultant 941 residueList941 (by norm_num) (by decide +kernel)
def mark941 : CheckedMark := ⟨941,.listed residueList941,maskOK941⟩
#print axioms maskOK941
def residueList967 : List Nat := [966]
theorem maskOK967 : readyCompact 967 (.listed residueList967)=true :=
  ready_by_resultant 967 residueList967 (by norm_num) (by decide +kernel)
def mark967 : CheckedMark := ⟨967,.listed residueList967,maskOK967⟩
#print axioms maskOK967
def residueList977 : List Nat := [402, 404, 751]
theorem maskOK977 : readyCompact 977 (.listed residueList977)=true :=
  ready_by_resultant 977 residueList977 (by norm_num) (by decide +kernel)
def mark977 : CheckedMark := ⟨977,.listed residueList977,maskOK977⟩
#print axioms maskOK977
def residueList991 : List Nat := [352, 545]
theorem maskOK991 : readyCompact 991 (.listed residueList991)=true :=
  ready_by_resultant 991 residueList991 (by norm_num) (by decide +kernel)
def mark991 : CheckedMark := ⟨991,.listed residueList991,maskOK991⟩
#print axioms maskOK991
def residueList1009 : List Nat := [13, 49, 203, 205, 361, 419, 617, 622, 785, 946, 948]
theorem maskOK1009 : readyCompact 1009 (.listed residueList1009)=true :=
  ready_by_resultant 1009 residueList1009 (by norm_num) (by decide +kernel)
def mark1009 : CheckedMark := ⟨1009,.listed residueList1009,maskOK1009⟩
#print axioms maskOK1009
def residueList1013 : List Nat := [46]
theorem maskOK1013 : readyCompact 1013 (.listed residueList1013)=true :=
  ready_by_resultant 1013 residueList1013 (by norm_num) (by decide +kernel)
def mark1013 : CheckedMark := ⟨1013,.listed residueList1013,maskOK1013⟩
#print axioms maskOK1013
def residueList1021 : List Nat := [305, 457, 615, 817, 902]
theorem maskOK1021 : readyCompact 1021 (.listed residueList1021)=true :=
  ready_by_resultant 1021 residueList1021 (by norm_num) (by decide +kernel)
def mark1021 : CheckedMark := ⟨1021,.listed residueList1021,maskOK1021⟩
#print axioms maskOK1021
def residueList1051 : List Nat := [72, 761, 830, 1050]
theorem maskOK1051 : readyCompact 1051 (.listed residueList1051)=true :=
  ready_by_resultant 1051 residueList1051 (by norm_num) (by decide +kernel)
def mark1051 : CheckedMark := ⟨1051,.listed residueList1051,maskOK1051⟩
#print axioms maskOK1051
def residueList1069 : List Nat := [369]
theorem maskOK1069 : readyCompact 1069 (.listed residueList1069)=true :=
  ready_by_resultant 1069 residueList1069 (by norm_num) (by decide +kernel)
def mark1069 : CheckedMark := ⟨1069,.listed residueList1069,maskOK1069⟩
#print axioms maskOK1069
def residueList1091 : List Nat := [369]
theorem maskOK1091 : readyCompact 1091 (.listed residueList1091)=true :=
  ready_by_resultant 1091 residueList1091 (by norm_num) (by decide +kernel)
def mark1091 : CheckedMark := ⟨1091,.listed residueList1091,maskOK1091⟩
#print axioms maskOK1091
def residueList1093 : List Nat := [324, 704, 1092]
theorem maskOK1093 : readyCompact 1093 (.listed residueList1093)=true :=
  ready_by_resultant 1093 residueList1093 (by norm_num) (by decide +kernel)
def mark1093 : CheckedMark := ⟨1093,.listed residueList1093,maskOK1093⟩
#print axioms maskOK1093
def residueList1117 : List Nat := [265]
theorem maskOK1117 : readyCompact 1117 (.listed residueList1117)=true :=
  ready_by_resultant 1117 residueList1117 (by norm_num) (by decide +kernel)
def mark1117 : CheckedMark := ⟨1117,.listed residueList1117,maskOK1117⟩
#print axioms maskOK1117
def residueList1151 : List Nat := [110]
theorem maskOK1151 : readyCompact 1151 (.listed residueList1151)=true :=
  ready_by_resultant 1151 residueList1151 (by norm_num) (by decide +kernel)
def mark1151 : CheckedMark := ⟨1151,.listed residueList1151,maskOK1151⟩
#print axioms maskOK1151
def residueList1153 : List Nat := [589, 1079]
theorem maskOK1153 : readyCompact 1153 (.listed residueList1153)=true :=
  ready_by_resultant 1153 residueList1153 (by norm_num) (by decide +kernel)
def mark1153 : CheckedMark := ⟨1153,.listed residueList1153,maskOK1153⟩
#print axioms maskOK1153
def residueList1171 : List Nat := [144, 841, 852, 904]
theorem maskOK1171 : readyCompact 1171 (.listed residueList1171)=true :=
  ready_by_resultant 1171 residueList1171 (by norm_num) (by decide +kernel)
def mark1171 : CheckedMark := ⟨1171,.listed residueList1171,maskOK1171⟩
#print axioms maskOK1171
def residueList1181 : List Nat := [58]
theorem maskOK1181 : readyCompact 1181 (.listed residueList1181)=true :=
  ready_by_resultant 1181 residueList1181 (by norm_num) (by decide +kernel)
def mark1181 : CheckedMark := ⟨1181,.listed residueList1181,maskOK1181⟩
#print axioms maskOK1181
def residueList1201 : List Nat := [206, 226, 480, 526, 635, 642, 693, 880, 996, 1033]
theorem maskOK1201 : readyCompact 1201 (.listed residueList1201)=true :=
  ready_by_resultant 1201 residueList1201 (by norm_num) (by decide +kernel)
def mark1201 : CheckedMark := ⟨1201,.listed residueList1201,maskOK1201⟩
#print axioms maskOK1201
def residueList1231 : List Nat := [525, 1058]
theorem maskOK1231 : readyCompact 1231 (.listed residueList1231)=true :=
  ready_by_resultant 1231 residueList1231 (by norm_num) (by decide +kernel)
def mark1231 : CheckedMark := ⟨1231,.listed residueList1231,maskOK1231⟩
#print axioms maskOK1231
def residueList1237 : List Nat := [420]
theorem maskOK1237 : readyCompact 1237 (.listed residueList1237)=true :=
  ready_by_resultant 1237 residueList1237 (by norm_num) (by decide +kernel)
def mark1237 : CheckedMark := ⟨1237,.listed residueList1237,maskOK1237⟩
#print axioms maskOK1237
def residueList1249 : List Nat := [59]
theorem maskOK1249 : readyCompact 1249 (.listed residueList1249)=true :=
  ready_by_resultant 1249 residueList1249 (by norm_num) (by decide +kernel)
def mark1249 : CheckedMark := ⟨1249,.listed residueList1249,maskOK1249⟩
#print axioms maskOK1249
def residueList1279 : List Nat := [1049]
theorem maskOK1279 : readyCompact 1279 (.listed residueList1279)=true :=
  ready_by_resultant 1279 residueList1279 (by norm_num) (by decide +kernel)
def mark1279 : CheckedMark := ⟨1279,.listed residueList1279,maskOK1279⟩
#print axioms maskOK1279
def residueList1291 : List Nat := [43, 693]
theorem maskOK1291 : readyCompact 1291 (.listed residueList1291)=true :=
  ready_by_resultant 1291 residueList1291 (by norm_num) (by decide +kernel)
def mark1291 : CheckedMark := ⟨1291,.listed residueList1291,maskOK1291⟩
#print axioms maskOK1291
def residueList1297 : List Nat := [133, 686, 744, 863, 965, 1189, 1265]
theorem maskOK1297 : readyCompact 1297 (.listed residueList1297)=true :=
  ready_by_resultant 1297 residueList1297 (by norm_num) (by decide +kernel)
def mark1297 : CheckedMark := ⟨1297,.listed residueList1297,maskOK1297⟩
#print axioms maskOK1297
def residueList1321 : List Nat := [37]
theorem maskOK1321 : readyCompact 1321 (.listed residueList1321)=true :=
  ready_by_resultant 1321 residueList1321 (by norm_num) (by decide +kernel)
def mark1321 : CheckedMark := ⟨1321,.listed residueList1321,maskOK1321⟩
#print axioms maskOK1321
def residueList1381 : List Nat := [450, 512, 609, 704, 1276]
theorem maskOK1381 : readyCompact 1381 (.listed residueList1381)=true :=
  ready_by_resultant 1381 residueList1381 (by norm_num) (by decide +kernel)
def mark1381 : CheckedMark := ⟨1381,.listed residueList1381,maskOK1381⟩
#print axioms maskOK1381
def residueList1429 : List Nat := [1329]
theorem maskOK1429 : readyCompact 1429 (.listed residueList1429)=true :=
  ready_by_resultant 1429 residueList1429 (by norm_num) (by decide +kernel)
def mark1429 : CheckedMark := ⟨1429,.listed residueList1429,maskOK1429⟩
#print axioms maskOK1429
def residueList1453 : List Nat := [136]
theorem maskOK1453 : readyCompact 1453 (.listed residueList1453)=true :=
  ready_by_resultant 1453 residueList1453 (by norm_num) (by decide +kernel)
def mark1453 : CheckedMark := ⟨1453,.listed residueList1453,maskOK1453⟩
#print axioms maskOK1453
def residueList1471 : List Nat := [477, 1061]
theorem maskOK1471 : readyCompact 1471 (.listed residueList1471)=true :=
  ready_by_resultant 1471 residueList1471 (by norm_num) (by decide +kernel)
def mark1471 : CheckedMark := ⟨1471,.listed residueList1471,maskOK1471⟩
#print axioms maskOK1471
def residueList1489 : List Nat := [398]
theorem maskOK1489 : readyCompact 1489 (.listed residueList1489)=true :=
  ready_by_resultant 1489 residueList1489 (by norm_num) (by decide +kernel)
def mark1489 : CheckedMark := ⟨1489,.listed residueList1489,maskOK1489⟩
#print axioms maskOK1489
def residueList1579 : List Nat := [1279]
theorem maskOK1579 : readyCompact 1579 (.listed residueList1579)=true :=
  ready_by_resultant 1579 residueList1579 (by norm_num) (by decide +kernel)
def mark1579 : CheckedMark := ⟨1579,.listed residueList1579,maskOK1579⟩
#print axioms maskOK1579
def residueList1597 : List Nat := [1049]
theorem maskOK1597 : readyCompact 1597 (.listed residueList1597)=true :=
  ready_by_resultant 1597 residueList1597 (by norm_num) (by decide +kernel)
def mark1597 : CheckedMark := ⟨1597,.listed residueList1597,maskOK1597⟩
#print axioms maskOK1597
def residueList1601 : List Nat := [1187]
theorem maskOK1601 : readyCompact 1601 (.listed residueList1601)=true :=
  ready_by_resultant 1601 residueList1601 (by norm_num) (by decide +kernel)
def mark1601 : CheckedMark := ⟨1601,.listed residueList1601,maskOK1601⟩
#print axioms maskOK1601
def residueList1621 : List Nat := [494, 710, 751, 983]
theorem maskOK1621 : readyCompact 1621 (.listed residueList1621)=true :=
  ready_by_resultant 1621 residueList1621 (by norm_num) (by decide +kernel)
def mark1621 : CheckedMark := ⟨1621,.listed residueList1621,maskOK1621⟩
#print axioms maskOK1621
def residueList1657 : List Nat := [929, 1419]
theorem maskOK1657 : readyCompact 1657 (.listed residueList1657)=true :=
  ready_by_resultant 1657 residueList1657 (by norm_num) (by decide +kernel)
def mark1657 : CheckedMark := ⟨1657,.listed residueList1657,maskOK1657⟩
#print axioms maskOK1657
def residueList1721 : List Nat := [216, 474]
theorem maskOK1721 : readyCompact 1721 (.listed residueList1721)=true :=
  ready_by_resultant 1721 residueList1721 (by norm_num) (by decide +kernel)
def mark1721 : CheckedMark := ⟨1721,.listed residueList1721,maskOK1721⟩
#print axioms maskOK1721
def residueList1747 : List Nat := [697]
theorem maskOK1747 : readyCompact 1747 (.listed residueList1747)=true :=
  ready_by_resultant 1747 residueList1747 (by norm_num) (by decide +kernel)
def mark1747 : CheckedMark := ⟨1747,.listed residueList1747,maskOK1747⟩
#print axioms maskOK1747
def residueList1801 : List Nat := [169, 375, 769, 775]
theorem maskOK1801 : readyCompact 1801 (.listed residueList1801)=true :=
  ready_by_resultant 1801 residueList1801 (by norm_num) (by decide +kernel)
def mark1801 : CheckedMark := ⟨1801,.listed residueList1801,maskOK1801⟩
#print axioms maskOK1801
def residueList1861 : List Nat := [363]
theorem maskOK1861 : readyCompact 1861 (.listed residueList1861)=true :=
  ready_by_resultant 1861 residueList1861 (by norm_num) (by decide +kernel)
def mark1861 : CheckedMark := ⟨1861,.listed residueList1861,maskOK1861⟩
#print axioms maskOK1861
def residueList1873 : List Nat := [330, 440, 950, 1026]
theorem maskOK1873 : readyCompact 1873 (.listed residueList1873)=true :=
  ready_by_resultant 1873 residueList1873 (by norm_num) (by decide +kernel)
def mark1873 : CheckedMark := ⟨1873,.listed residueList1873,maskOK1873⟩
#print axioms maskOK1873
def residueList1993 : List Nat := [1805]
theorem maskOK1993 : readyCompact 1993 (.listed residueList1993)=true :=
  ready_by_resultant 1993 residueList1993 (by norm_num) (by decide +kernel)
def mark1993 : CheckedMark := ⟨1993,.listed residueList1993,maskOK1993⟩
#print axioms maskOK1993
def residueList2017 : List Nat := [54, 172, 1968]
theorem maskOK2017 : readyCompact 2017 (.listed residueList2017)=true :=
  ready_by_resultant 2017 residueList2017 (by norm_num) (by decide +kernel)
def mark2017 : CheckedMark := ⟨2017,.listed residueList2017,maskOK2017⟩
#print axioms maskOK2017
def residueList2053 : List Nat := [245]
theorem maskOK2053 : readyCompact 2053 (.listed residueList2053)=true :=
  ready_by_resultant 2053 residueList2053 (by norm_num) (by decide +kernel)
def mark2053 : CheckedMark := ⟨2053,.listed residueList2053,maskOK2053⟩
#print axioms maskOK2053
def residueList2081 : List Nat := [913]
theorem maskOK2081 : readyCompact 2081 (.listed residueList2081)=true :=
  ready_by_resultant 2081 residueList2081 (by norm_num) (by decide +kernel)
def mark2081 : CheckedMark := ⟨2081,.listed residueList2081,maskOK2081⟩
#print axioms maskOK2081
def residueList2089 : List Nat := [1736, 1756]
theorem maskOK2089 : readyCompact 2089 (.listed residueList2089)=true :=
  ready_by_resultant 2089 residueList2089 (by norm_num) (by decide +kernel)
def mark2089 : CheckedMark := ⟨2089,.listed residueList2089,maskOK2089⟩
#print axioms maskOK2089
def residueList2111 : List Nat := [1078]
theorem maskOK2111 : readyCompact 2111 (.listed residueList2111)=true :=
  ready_by_resultant 2111 residueList2111 (by norm_num) (by decide +kernel)
def mark2111 : CheckedMark := ⟨2111,.listed residueList2111,maskOK2111⟩
#print axioms maskOK2111
def residueList2221 : List Nat := [2220]
theorem maskOK2221 : readyCompact 2221 (.listed residueList2221)=true :=
  ready_by_resultant 2221 residueList2221 (by norm_num) (by decide +kernel)
def mark2221 : CheckedMark := ⟨2221,.listed residueList2221,maskOK2221⟩
#print axioms maskOK2221
def residueList2281 : List Nat := [341, 480]
theorem maskOK2281 : readyCompact 2281 (.listed residueList2281)=true :=
  ready_by_resultant 2281 residueList2281 (by norm_num) (by decide +kernel)
def mark2281 : CheckedMark := ⟨2281,.listed residueList2281,maskOK2281⟩
#print axioms maskOK2281
def residueList2287 : List Nat := [543]
theorem maskOK2287 : readyCompact 2287 (.listed residueList2287)=true :=
  ready_by_resultant 2287 residueList2287 (by norm_num) (by decide +kernel)
def mark2287 : CheckedMark := ⟨2287,.listed residueList2287,maskOK2287⟩
#print axioms maskOK2287
def residueList2309 : List Nat := [2]
theorem maskOK2309 : readyCompact 2309 (.listed residueList2309)=true :=
  ready_by_resultant 2309 residueList2309 (by norm_num) (by decide +kernel)
def mark2309 : CheckedMark := ⟨2309,.listed residueList2309,maskOK2309⟩
#print axioms maskOK2309
def residueList2341 : List Nat := [705, 1046, 1623]
theorem maskOK2341 : readyCompact 2341 (.listed residueList2341)=true :=
  ready_by_resultant 2341 residueList2341 (by norm_num) (by decide +kernel)
def mark2341 : CheckedMark := ⟨2341,.listed residueList2341,maskOK2341⟩
#print axioms maskOK2341
def residueList2381 : List Nat := [1945]
theorem maskOK2381 : readyCompact 2381 (.listed residueList2381)=true :=
  ready_by_resultant 2381 residueList2381 (by norm_num) (by decide +kernel)
def mark2381 : CheckedMark := ⟨2381,.listed residueList2381,maskOK2381⟩
#print axioms maskOK2381
def residueList2441 : List Nat := [1761]
theorem maskOK2441 : readyCompact 2441 (.listed residueList2441)=true :=
  ready_by_resultant 2441 residueList2441 (by norm_num) (by decide +kernel)
def mark2441 : CheckedMark := ⟨2441,.listed residueList2441,maskOK2441⟩
#print axioms maskOK2441
def residueList2521 : List Nat := [14, 676, 682, 1374, 1389, 1688, 1867]
theorem maskOK2521 : readyCompact 2521 (.listed residueList2521)=true :=
  ready_by_resultant 2521 residueList2521 (by norm_num) (by decide +kernel)
def mark2521 : CheckedMark := ⟨2521,.listed residueList2521,maskOK2521⟩
#print axioms maskOK2521
def residueList2593 : List Nat := [355, 497, 1185, 1365, 2389]
theorem maskOK2593 : readyCompact 2593 (.listed residueList2593)=true :=
  ready_by_resultant 2593 residueList2593 (by norm_num) (by decide +kernel)
def mark2593 : CheckedMark := ⟨2593,.listed residueList2593,maskOK2593⟩
#print axioms maskOK2593
def residueList2617 : List Nat := [2010]
theorem maskOK2617 : readyCompact 2617 (.listed residueList2617)=true :=
  ready_by_resultant 2617 residueList2617 (by norm_num) (by decide +kernel)
def mark2617 : CheckedMark := ⟨2617,.listed residueList2617,maskOK2617⟩
#print axioms maskOK2617
def residueList2729 : List Nat := [2]
theorem maskOK2729 : readyCompact 2729 (.listed residueList2729)=true :=
  ready_by_resultant 2729 residueList2729 (by norm_num) (by decide +kernel)
def mark2729 : CheckedMark := ⟨2729,.listed residueList2729,maskOK2729⟩
#print axioms maskOK2729
def residueList2731 : List Nat := [755]
theorem maskOK2731 : readyCompact 2731 (.listed residueList2731)=true :=
  ready_by_resultant 2731 residueList2731 (by norm_num) (by decide +kernel)
def mark2731 : CheckedMark := ⟨2731,.listed residueList2731,maskOK2731⟩
#print axioms maskOK2731
def residueList2971 : List Nat := [2315]
theorem maskOK2971 : readyCompact 2971 (.listed residueList2971)=true :=
  ready_by_resultant 2971 residueList2971 (by norm_num) (by decide +kernel)
def mark2971 : CheckedMark := ⟨2971,.listed residueList2971,maskOK2971⟩
#print axioms maskOK2971
def residueList3001 : List Nat := [1380, 1705]
theorem maskOK3001 : readyCompact 3001 (.listed residueList3001)=true :=
  ready_by_resultant 3001 residueList3001 (by norm_num) (by decide +kernel)
def mark3001 : CheckedMark := ⟨3001,.listed residueList3001,maskOK3001⟩
#print axioms maskOK3001
def residueList3121 : List Nat := [1749, 2048, 2178, 2445]
theorem maskOK3121 : readyCompact 3121 (.listed residueList3121)=true :=
  ready_by_resultant 3121 residueList3121 (by norm_num) (by decide +kernel)
def mark3121 : CheckedMark := ⟨3121,.listed residueList3121,maskOK3121⟩
#print axioms maskOK3121
def residueList3169 : List Nat := [988, 1712]
theorem maskOK3169 : readyCompact 3169 (.listed residueList3169)=true :=
  ready_by_resultant 3169 residueList3169 (by norm_num) (by decide +kernel)
def mark3169 : CheckedMark := ⟨3169,.listed residueList3169,maskOK3169⟩
#print axioms maskOK3169
def residueList3217 : List Nat := [1424, 2250]
theorem maskOK3217 : readyCompact 3217 (.listed residueList3217)=true :=
  ready_by_resultant 3217 residueList3217 (by norm_num) (by decide +kernel)
def mark3217 : CheckedMark := ⟨3217,.listed residueList3217,maskOK3217⟩
#print axioms maskOK3217
def residueList3361 : List Nat := [983]
theorem maskOK3361 : readyCompact 3361 (.listed residueList3361)=true :=
  ready_by_resultant 3361 residueList3361 (by norm_num) (by decide +kernel)
def mark3361 : CheckedMark := ⟨3361,.listed residueList3361,maskOK3361⟩
#print axioms maskOK3361
def residueList3373 : List Nat := [1309]
theorem maskOK3373 : readyCompact 3373 (.listed residueList3373)=true :=
  ready_by_resultant 3373 residueList3373 (by norm_num) (by decide +kernel)
def mark3373 : CheckedMark := ⟨3373,.listed residueList3373,maskOK3373⟩
#print axioms maskOK3373
def residueList3637 : List Nat := [2611]
theorem maskOK3637 : readyCompact 3637 (.listed residueList3637)=true :=
  ready_by_resultant 3637 residueList3637 (by norm_num) (by decide +kernel)
def mark3637 : CheckedMark := ⟨3637,.listed residueList3637,maskOK3637⟩
#print axioms maskOK3637
def residueList3761 : List Nat := [820]
theorem maskOK3761 : readyCompact 3761 (.listed residueList3761)=true :=
  ready_by_resultant 3761 residueList3761 (by norm_num) (by decide +kernel)
def mark3761 : CheckedMark := ⟨3761,.listed residueList3761,maskOK3761⟩
#print axioms maskOK3761
def residueList4211 : List Nat := [2]
theorem maskOK4211 : readyCompact 4211 (.listed residueList4211)=true :=
  ready_by_resultant 4211 residueList4211 (by norm_num) (by decide +kernel)
def mark4211 : CheckedMark := ⟨4211,.listed residueList4211,maskOK4211⟩
#print axioms maskOK4211
def residueList4721 : List Nat := [2832]
theorem maskOK4721 : readyCompact 4721 (.listed residueList4721)=true :=
  ready_by_resultant 4721 residueList4721 (by norm_num) (by decide +kernel)
def mark4721 : CheckedMark := ⟨4721,.listed residueList4721,maskOK4721⟩
#print axioms maskOK4721
def residueList4789 : List Nat := [3953]
theorem maskOK4789 : readyCompact 4789 (.listed residueList4789)=true :=
  ready_by_resultant 4789 residueList4789 (by norm_num) (by decide +kernel)
def mark4789 : CheckedMark := ⟨4789,.listed residueList4789,maskOK4789⟩
#print axioms maskOK4789
def marks104 : Array CheckedMark := #[mark29,mark43,mark47,mark71,mark89,mark101,mark113,mark127,mark131,mark137,mark139,mark149,mark151,mark157,mark163,mark173,mark179,mark191,mark193,mark197,mark199,mark211,mark223,mark229,mark233,mark239,mark251,mark257,mark277,mark281,mark283,mark293,mark307,mark311,mark313,mark337,mark347,mark349,mark353,mark373,mark379,mark397,mark401,mark409,mark419,mark421,mark433,mark439,mark449,mark457,mark461,mark479,mark487,mark491,mark499,mark521,mark523,mark557,mark569,mark571,mark577,mark593,mark607,mark613,mark617,mark631,mark641,mark673,mark677,mark691,mark701,mark733,mark739,mark751,mark757,mark761,mark769,mark809,mark811,mark821,mark829,mark859,mark863,mark877,mark881,mark883,mark911,mark919,mark937,mark941,mark967,mark977,mark991,mark1009,mark1013,mark1021,mark1051,mark1069,mark1091,mark1093,mark1117,mark1151,mark1153,mark1171,mark1181,mark1201,mark1231,mark1237,mark1249,mark1279,mark1291,mark1297,mark1321,mark1381,mark1429,mark1453,mark1471,mark1489,mark1579,mark1597,mark1601,mark1621,mark1657,mark1721,mark1747,mark1801,mark1861,mark1873,mark1993,mark2017,mark2053,mark2081,mark2089,mark2111,mark2221,mark2281,mark2287,mark2309,mark2341,mark2381,mark2441,mark2521,mark2593,mark2617,mark2729,mark2731,mark2971,mark3001,mark3121,mark3169,mark3217,mark3361,mark3373,mark3637,mark3761,mark4211,mark4721,mark4789]
end CubicPhase104mod360
