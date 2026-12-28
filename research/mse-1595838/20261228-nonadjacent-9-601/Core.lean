import Lean.Elab.Tactic.Omega
/-
Core-only integer certificate for the complete Fibonacci-totient block [9,601].
Kernel checks the rank permutation and 592 neighbor cross-products. A function
satisfying the Euler-product interval bounds is then injective on the 593
indices. This file checks the arithmetic and the transitivity argument; the
Mathlib Nat.totient adapter is a separate stock candidate.
The generic computation is adapted from @para1lel PR #375561 (Apache-2.0).
-/

namespace FibTotientAllPairs9to601

private def fibFastLoop : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => fibFastLoop k b (a + b)

private def fibFast (n : Nat) : Nat := fibFastLoop n 0 1

private def stripPow : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, rem, acc => (rem, acc)
  | fuel + 1, d, rem, acc =>
    if rem % d = 0 then stripPow fuel d (rem / d) (acc * d)
    else (rem, acc)

private def trialLoop : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, rem, num, den => (rem, num, den)
  | steps + 1, d, rem, num, den =>
    if rem % d = 0 then
      let res := stripPow rem d rem 1
      trialLoop steps (d + 1) res.1 (num * (d - 1)) (den * d)
    else
      trialLoop steps (d + 1) rem num den

private def countPowAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, rem, B, pw =>
    if rem < pw then 0
    else 1 + countPowAux fuel rem B (pw * B)

private def countPow (rem B : Nat) : Nat := countPowAux (Nat.log2 rem + 1) rem B B

private def totBounds (m B : Nat) : Nat × Nat × Nat × Nat :=
  let (rem, num, den) := trialLoop (B - 2) 2 m 1 1
  let k := countPow rem B
  (m * num * (B - 1) ^ k, den * B ^ k, m * num, den)


private def totientRank : List Nat :=
  [9, 10, 12, 11, 13, 15, 14, 16, 18, 17,
   20, 19, 21, 24, 22, 23, 25, 27, 26, 28,
   30, 29, 32, 31, 33, 36, 34, 35, 37, 39,
   38, 40, 42, 41, 45, 43, 44, 48, 46, 47,
   49, 50, 51, 52, 54, 53, 55, 56, 57, 60,
   58, 59, 61, 63, 62, 64, 66, 65, 67, 68,
   69, 72, 70, 71, 73, 75, 74, 76, 78, 77,
   80, 79, 81, 84, 82, 83, 85, 87, 86, 88,
   90, 89, 91, 92, 93, 96, 94, 95, 97, 99,
   98, 100, 102, 101, 104, 105, 103, 108, 106, 107,
   109, 110, 111, 112, 114, 113, 115, 116, 117, 120,
   118, 119, 121, 123, 122, 124, 126, 125, 128, 127,
   129, 130, 132, 131, 133, 135, 134, 136, 138, 137,
   140, 139, 141, 144, 142, 143, 145, 147, 146, 148,
   150, 149, 152, 151, 153, 156, 154, 155, 157, 159,
   158, 160, 162, 161, 163, 165, 164, 168, 166, 167,
   169, 170, 171, 172, 174, 173, 175, 176, 177, 180,
   178, 179, 181, 183, 182, 184, 185, 186, 187, 188,
   189, 190, 192, 191, 193, 195, 194, 196, 198, 197,
   200, 199, 201, 204, 202, 203, 205, 207, 206, 208,
   210, 209, 211, 212, 213, 216, 214, 215, 217, 219,
   218, 220, 222, 221, 224, 225, 223, 228, 226, 227,
   229, 230, 231, 232, 234, 233, 235, 236, 237, 240,
   238, 239, 241, 243, 242, 244, 245, 246, 248, 247,
   249, 252, 250, 251, 253, 255, 254, 256, 258, 257,
   260, 259, 261, 264, 262, 263, 265, 267, 266, 268,
   270, 269, 272, 271, 273, 276, 274, 275, 277, 279,
   280, 278, 282, 281, 285, 283, 284, 288, 286, 287,
   289, 290, 291, 292, 294, 293, 295, 296, 297, 300,
   298, 299, 301, 303, 302, 304, 306, 305, 308, 307,
   309, 312, 310, 311, 315, 313, 314, 316, 318, 317,
   320, 319, 321, 324, 322, 323, 325, 327, 326, 328,
   330, 329, 331, 332, 333, 336, 334, 335, 337, 339,
   338, 340, 342, 341, 343, 344, 345, 348, 346, 347,
   349, 350, 351, 352, 354, 353, 355, 356, 357, 360,
   358, 359, 361, 363, 362, 364, 365, 366, 368, 367,
   369, 370, 372, 371, 373, 375, 374, 376, 378, 377,
   380, 379, 381, 384, 382, 383, 385, 387, 386, 388,
   390, 389, 392, 391, 393, 396, 394, 395, 397, 399,
   398, 400, 402, 401, 405, 403, 404, 408, 406, 407,
   409, 410, 411, 412, 414, 413, 415, 416, 417, 420,
   418, 419, 421, 423, 422, 424, 425, 426, 427, 428,
   429, 432, 430, 431, 433, 435, 434, 436, 438, 437,
   440, 439, 441, 444, 442, 443, 445, 447, 446, 448,
   450, 449, 451, 452, 453, 456, 454, 455, 457, 459,
   458, 460, 462, 461, 464, 463, 465, 468, 466, 467,
   469, 470, 471, 472, 474, 473, 475, 476, 477, 480,
   478, 479, 481, 483, 482, 484, 486, 485, 488, 487,
   489, 490, 492, 491, 495, 493, 494, 496, 498, 497,
   500, 499, 501, 504, 502, 503, 505, 507, 506, 508,
   510, 509, 512, 511, 513, 516, 514, 515, 517, 519,
   518, 520, 522, 521, 525, 523, 524, 528, 526, 527,
   529, 530, 531, 532, 534, 533, 535, 536, 537, 540,
   538, 539, 541, 543, 542, 544, 546, 545, 547, 548,
   549, 550, 552, 551, 553, 555, 554, 556, 558, 557,
   560, 559, 561, 564, 562, 563, 565, 567, 566, 568,
   570, 569, 571, 572, 573, 576, 574, 575, 577, 579,
   578, 580, 582, 581, 584, 585, 583, 588, 586, 587,
   589, 590, 591, 592, 594, 593, 595, 596, 597, 600,
   598, 599, 601]

private def neighborSchedule : List (Nat × Nat) :=
  [(0, 3), (4, 2), (2, 3), (0, 2), (0, 22), (4, 6), (0, 4), (2, 3), (1, 10), (0, 3),
   (10, 14), (0, 10), (1, 2), (6, 10), (0, 10), (0, 4), (0, 14), (1, 22), (0, 10), (2, 10),
   (4, 10), (0, 6), (6, 46), (0, 22), (1, 4), (2, 30), (0, 22), (0, 10), (0, 22), (1, 30),
   (0, 46), (2, 10), (1, 30), (0, 10), (62, 158), (0, 62), (2, 6), (6, 22), (0, 14), (0, 10),
   (0, 30), (10, 46), (1, 14), (2, 14), (22, 22), (0, 14), (4, 126), (6, 22), (1, 10), (4, 22),
   (0, 22), (0, 10), (0, 46), (14, 30), (0, 22), (2, 14), (198, 2998), (0, 14), (0, 98), (2, 46),
   (1, 10), (126, 318), (0, 22), (0, 14), (0, 198), (4, 22), (0, 22), (2, 22), (1, 62), (0, 22),
   (10, 30), (0, 46), (1, 14), (14, 46), (0, 30), (0, 22), (4, 30), (1, 46), (0, 30), (6, 22),
   (4, 30), (0, 14), (14, 78), (2, 62), (1, 14), (6, 46), (0, 46), (4, 14), (0, 62), (22, 62),
   (0, 46), (2, 22), (1, 62), (0, 22), (6, 254), (62, 198), (0, 14), (22, 62), (0, 30), (0, 22),
   (0, 62), (10, 126), (1, 30), (6, 22), (1, 62), (0, 22), (4, 46), (2, 98), (1, 30), (6, 30),
   (0, 46), (0, 22), (0, 62), (1, 62), (0, 30), (2, 30), (30, 62), (0, 22), (6, 158), (0, 62),
   (1, 22), (10, 78), (2, 30), (0, 22), (46, 198), (4, 46), (0, 46), (6, 22), (1, 78), (0, 30),
   (10, 62), (0, 62), (1, 22), (6, 62), (0, 46), (0, 30), (4, 46), (14, 62), (0, 46), (2, 46),
   (4, 46), (0, 30), (6, 198), (0, 78), (1, 22), (254, 498), (14, 62), (4, 22), (0, 78), (1, 98),
   (0, 318), (6, 22), (22, 78), (0, 30), (0, 748), (98, 254), (2, 22), (14, 62), (0, 46), (0, 30),
   (0, 98), (10, 1498), (1, 30), (2, 46), (1, 98), (0, 46), (14, 98), (6, 62), (1, 46), (10, 46),
   (0, 46), (0, 30), (0, 78), (1, 158), (14, 46), (6, 30), (158, 498), (1, 30), (0, 254), (2, 498),
   (1, 30), (998, 3998), (2, 46), (0, 30), (0, 748), (4, 62), (0, 62), (2, 46), (1, 98), (0, 46),
   (10, 62), (0, 78), (1, 30), (2, 158), (0, 62), (0, 46), (4, 62), (1, 98), (0, 62), (6, 62),
   (14, 46), (0, 30), (0, 254), (2, 126), (1, 46), (6, 78), (0, 98), (4, 30), (14, 78), (1, 126),
   (0, 126), (10, 30), (1, 126), (0, 46), (30, 126), (62, 748), (0, 30), (2, 158), (0, 62), (0, 46),
   (0, 158), (158, 748), (1, 46), (2, 46), (22, 78), (0, 46), (4, 98), (2, 126), (1, 62), (6, 62),
   (0, 62), (0, 46), (0, 126), (22, 98), (0, 62), (2, 62), (14, 254), (1, 30), (6, 498), (0, 98),
   (1, 46), (126, 382), (4, 46), (0, 46), (98, 498), (4, 78), (0, 78), (2, 46), (1, 126), (0, 46),
   (10, 158), (14, 98), (1, 46), (6, 98), (0, 62), (0, 46), (4, 62), (1, 318), (0, 62), (2, 126),
   (10, 62), (0, 46), (46, 254), (0, 158), (1, 46), (2, 198), (0, 126), (0, 46), (0, 126), (22, 126),
   (78, 382), (0, 30), (1, 126), (0, 46), (998, 1998), (0, 318), (2, 46), (22, 78), (0, 78), (0, 46),
   (0, 198), (10, 254), (1, 46), (2, 62), (30, 98), (0, 62), (4, 198), (6, 126), (1, 62), (10, 78),
   (0, 78), (0, 46), (14, 98), (1, 158), (0, 98), (2, 62), (22, 254), (0, 46), (46, 382), (0, 126),
   (1, 46), (126, 748), (4, 62), (0, 46), (62, 254), (0, 78), (0, 78), (2, 62), (1, 158), (0, 78),
   (10, 98), (0, 126), (1, 46), (62, 198), (0, 78), (0, 62), (4, 78), (1, 158), (0, 98), (6, 78),
   (10, 78), (0, 46), (0, 382), (2, 254), (1, 62), (14, 98), (0, 126), (0, 46), (0, 126), (1, 158),
   (0, 158), (10, 46), (46, 98), (0, 46), (98, 1998), (6, 318), (1, 46), (2, 254), (0, 78), (0, 46),
   (0, 1498), (78, 198), (1, 78), (2, 62), (1, 158), (0, 62), (4, 126), (2, 318), (14, 78), (6, 78),
   (0, 98), (0, 46), (0, 158), (1, 198), (0, 98), (2, 62), (4, 2998), (1, 46), (46, 318), (0, 198),
   (1, 62), (10, 198), (2, 78), (14, 46), (0, 998), (4, 98), (0, 98), (6, 78), (22, 98), (0, 62),
   (10, 158), (0, 158), (1, 62), (6, 126), (0, 98), (0, 78), (4, 98), (22, 158), (0, 78), (2, 126),
   (10, 78), (0, 62), (30, 198), (0, 158), (1, 62), (22, 158), (0, 158), (4, 46), (0, 254), (14, 158),
   (0, 1498), (6, 46), (1, 198), (0, 62), (62, 748), (0, 498), (2, 46), (22, 198), (14, 78), (0, 62),
   (0, 254), (10, 318), (1, 62), (2, 78), (22, 158), (14, 62), (4, 318), (6, 126), (1, 78), (10, 98),
   (0, 98), (0, 62), (0, 198), (22, 158), (0, 126), (6, 62), (4, 2998), (1, 62), (14, 254), (2, 254),
   (1, 62), (46, 254), (10, 62), (0, 62), (0, 1498), (4, 158), (14, 78), (2, 78), (1, 254), (0, 98),
   (10, 126), (0, 318), (14, 46), (2, 318), (0, 98), (0, 78), (4, 98), (1, 198), (0, 158), (14, 98),
   (22, 78), (0, 62), (0, 498), (2, 254), (1, 62), (6, 158), (0, 254), (4, 46), (0, 254), (22, 158),
   (0, 198), (10, 62), (14, 158), (0, 62), (46, 382), (0, 1498), (4, 46), (22, 198), (0, 126), (0, 62),
   (14, 198), (10, 382), (1, 98), (2, 78), (1, 254), (0, 78), (4, 254), (14, 198), (22, 98), (6, 98),
   (0, 126), (0, 62), (0, 254), (14, 158), (0, 98), (2, 98), (22, 382), (0, 62), (6, 498), (0, 198),
   (1, 78), (30, 158), (2, 98), (0, 62), (198, 748), (0, 126), (0, 126), (6, 78), (1, 318), (0, 78),
   (10, 198), (0, 198), (1, 98), (22, 98), (0, 126), (0, 78), (4, 126), (1, 254), (0, 98), (2, 158),
   (30, 98), (0, 78), (126, 1498), (14, 198), (1, 62), (2, 318), (0, 198), (0, 62), (0, 198), (1, 498),
   (78, 254), (6, 62), (22, 158), (0, 78), (62, 748), (0, 748), (2, 62), (22, 158), (0, 126), (0, 62),
   (0, 318), (10, 998), (1, 98), (14, 78), (1, 254), (0, 78), (4, 318), (6, 158), (1, 98), (22, 98),
   (0, 158), (14, 62), (0, 198), (1, 254), (0, 158), (2, 98), (78, 382), (4, 62), (0, 748), (2, 382),
   (1, 78), (748, 14998), (6, 78), (0, 78), (14, 498), (4, 126), (0, 126), (2, 126), (22, 158), (0, 126),
   (14, 126), (0, 198), (1, 62), (2, 382), (0, 126), (0, 98), (4, 158), (22, 158), (0, 158), (6, 126),
   (10, 126), (0, 78), (0, 1498), (2, 254), (1, 98), (22, 158), (14, 158), (4, 62), (0, 198), (1, 254),
   (0, 254), (4, 78), (1, 382), (0, 78), (6, 998), (62, 1998), (0, 62), (14, 254), (0, 126), (0, 78),
   (0, 318), (10, 498), (1, 126), (6, 98), (22, 198), (0, 98), (14, 158), (2, 318), (1, 126), (22, 98),
   (0, 126), (0, 78)]

private def idx (i : Nat) : Nat := totientRank.getD i 0

private def bx (i : Nat) : Nat := 2 + (neighborSchedule.getD i (0, 0)).1
private def by' (i : Nat) : Nat := 2 + (neighborSchedule.getD i (0, 0)).2

private def beforeAt (n m B C : Nat) : Bool :=
  let (_, _, u, ud) := totBounds (fibFast n) B
  let (l, ld, _, _) := totBounds (fibFast m) C
  decide (u * ld < l * ud)

private def edge (i : Nat) : Bool := beforeAt (idx i) (idx (i + 1)) (bx i) (by' i)

private theorem edgeBatch0 : (List.range' 0 37).all edge = true := by
  decide +kernel

private theorem edgeBatch37 : (List.range' 37 37).all edge = true := by
  decide +kernel

private theorem edgeBatch74 : (List.range' 74 37).all edge = true := by
  decide +kernel

private theorem edgeBatch111 : (List.range' 111 37).all edge = true := by
  decide +kernel

private theorem edgeBatch148 : (List.range' 148 37).all edge = true := by
  decide +kernel

private theorem edgeBatch185 : (List.range' 185 37).all edge = true := by
  decide +kernel

private theorem edgeBatch222 : (List.range' 222 37).all edge = true := by
  decide +kernel

private theorem edgeBatch259 : (List.range' 259 37).all edge = true := by
  decide +kernel

private theorem edgeBatch296 : (List.range' 296 37).all edge = true := by
  decide +kernel

private theorem edgeBatch333 : (List.range' 333 37).all edge = true := by
  decide +kernel

private theorem edgeBatch370 : (List.range' 370 37).all edge = true := by
  decide +kernel

private theorem edgeBatch407 : (List.range' 407 37).all edge = true := by
  decide +kernel

private theorem edgeBatch444 : (List.range' 444 37).all edge = true := by
  decide +kernel

private theorem edgeBatch481 : (List.range' 481 37).all edge = true := by
  decide +kernel

private theorem edgeBatch518 : (List.range' 518 37).all edge = true := by
  decide +kernel

private theorem edgeBatch555 : (List.range' 555 37).all edge = true := by
  decide +kernel

private theorem order_len : totientRank.length = 593 := by decide +kernel

private def insertIndex (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertIndex i js

private theorem insertIndex_perm (i : Nat) (l : List Nat) :
    (insertIndex i l).Perm (i :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    unfold insertIndex
    split
    · exact List.Perm.refl _
    · exact (ih.cons j).trans (List.Perm.swap i j js)

private def sortIndices : List Nat → List Nat
  | [] => []
  | i :: is => insertIndex i (sortIndices is)

private theorem sortIndices_perm (l : List Nat) : (sortIndices l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons i is ih =>
    exact (insertIndex_perm i (sortIndices is)).trans (ih.cons i)

private theorem order_perm : totientRank.Perm (List.range' 9 593) := by
  have hs : sortIndices totientRank = List.range' 9 593 := by
    decide +kernel
  have hp := sortIndices_perm totientRank
  rw [hs] at hp
  exact hp.symm


private theorem edgeAll (i : Nat) (h : i < 592) : edge i = true := by
  have edgeChunk {start : Nat} (hl : start ≤ i) (hh : i < start + 37)
      (ok : (List.range' start 37).all edge = true) : edge i = true :=
    List.all_eq_true.mp ok i (List.mem_range'.mpr ⟨i - start, by omega, by omega⟩)
  by_cases h0 : i < 37
  · exact edgeChunk (by omega) h0 edgeBatch0
  by_cases h1 : i < 74
  · exact edgeChunk (by omega) h1 edgeBatch37
  by_cases h2 : i < 111
  · exact edgeChunk (by omega) h2 edgeBatch74
  by_cases h3 : i < 148
  · exact edgeChunk (by omega) h3 edgeBatch111
  by_cases h4 : i < 185
  · exact edgeChunk (by omega) h4 edgeBatch148
  by_cases h5 : i < 222
  · exact edgeChunk (by omega) h5 edgeBatch185
  by_cases h6 : i < 259
  · exact edgeChunk (by omega) h6 edgeBatch222
  by_cases h7 : i < 296
  · exact edgeChunk (by omega) h7 edgeBatch259
  by_cases h8 : i < 333
  · exact edgeChunk (by omega) h8 edgeBatch296
  by_cases h9 : i < 370
  · exact edgeChunk (by omega) h9 edgeBatch333
  by_cases h10 : i < 407
  · exact edgeChunk (by omega) h10 edgeBatch370
  by_cases h11 : i < 444
  · exact edgeChunk (by omega) h11 edgeBatch407
  by_cases h12 : i < 481
  · exact edgeChunk (by omega) h12 edgeBatch444
  by_cases h13 : i < 518
  · exact edgeChunk (by omega) h13 edgeBatch481
  by_cases h14 : i < 555
  · exact edgeChunk (by omega) h14 edgeBatch518
  exact edgeChunk (by omega) h edgeBatch555

private theorem getD_eq_index {i : Nat} (h : i < totientRank.length) : idx i = totientRank[i] := by
  rw [idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem idx_bound (i : Nat) (hi : i < 593) :
    9 ≤ idx i ∧ idx i ≤ 601 := by
  have hi' : i < totientRank.length := by rw [order_len]; exact hi
  have hm : idx i ∈ totientRank := by
    rw [getD_eq_index hi']
    exact List.getElem_mem hi'
  rcases List.mem_range'.mp (order_perm.mem_iff.mp hm) with ⟨j, hj, hx⟩
  simp only [Nat.one_mul] at hx
  omega

/-- The exact integer intervals are sound for the sequence of values (v). -/
def boundsValid (v : Nat → Nat) : Prop :=
  ∀ i B : Nat, 9 ≤ i → i ≤ 601 → 2 ≤ B →
    let (ln, ld, un, ud) := totBounds (fibFast i) B
    ln ≤ v i * ld ∧ v i * ud ≤ un

private theorem beforeAt_sound {v : Nat → Nat} (h : boundsValid v) (x y B C : Nat)
    (hx₀ : 9 ≤ x) (hx₁ : x ≤ 601) (hy₀ : 9 ≤ y) (hy₁ : y ≤ 601)
    (hB : 2 ≤ B) (hC : 2 ≤ C) (hs : beforeAt x y B C = true) :
    v x < v y := by
  have hX := h x B hx₀ hx₁ hB
  have hY := h y C hy₀ hy₁ hC
  unfold beforeAt at hs
  rcases heX : totBounds (fibFast x) B with ⟨xl, xld, xu, xud⟩
  rcases heY : totBounds (fibFast y) C with ⟨yl, yld, yu, yud⟩
  rw [heX] at hX hs
  rw [heY] at hY hs
  dsimp only at hX hY hs
  have hs' : xu * yld < yl * xud := of_decide_eq_true hs
  have hleft : v x * (xud * yld) ≤ xu * yld := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hX.2
  have hright : yl * xud ≤ v y * (xud * yld) := by
    rw [Nat.mul_comm xud yld, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hY.1
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hleft hs') hright)

private theorem rankedSucc (v : Nat → Nat) (valid : boundsValid v) (i : Nat)
    (hi : i < 592) : v (idx i) < v (idx (i + 1)) := by
  have hx := idx_bound i (by omega)
  have hy := idx_bound (i + 1) (by omega)
  exact beforeAt_sound valid (idx i) (idx (i + 1)) (bx i) (by' i)
    hx.1 hx.2 hy.1 hy.2 (Nat.le_add_right 2 _) (Nat.le_add_right 2 _) (edgeAll i hi)

private theorem strict_from_succ (v : Nat → Nat)
    (hs : ∀ i : Nat, i < 592 → v i < v (i + 1))
    (i j : Nat) (hij : i < j) (hj : j ≤ 592) : v i < v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := hs j (by omega)
    by_cases heq : i = j
    · rw [heq]
      exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

/-- All 175,528 unordered pairs in the 593-element block are distinct when
the certified bounds are sound for the numerical function (v). -/
theorem block_pairwise_distinct (v : Nat → Nat) (valid : boundsValid v)
    (n m : Nat) (hn₀ : 9 ≤ n) (hn₁ : n ≤ 601) (hm₀ : 9 ≤ m) (hm₁ : m ≤ 601)
    (hne : n ≠ m) : v n ≠ v m := by
  have hnm : n ∈ totientRank :=
    order_perm.mem_iff.mpr (List.mem_range'.mpr ⟨n - 9, by omega, by omega⟩)
  have hmm : m ∈ totientRank :=
    order_perm.mem_iff.mpr (List.mem_range'.mpr ⟨m - 9, by omega, by omega⟩)
  obtain ⟨i, hi, hni⟩ := List.getElem_of_mem hnm
  obtain ⟨j, hj, hmj⟩ := List.getElem_of_mem hmm
  have hix : idx i = n := (getD_eq_index hi).trans hni
  have hjm : idx j = m := (getD_eq_index hj).trans hmj
  rw [order_len] at hi hj
  have hij : i ≠ j := by
    intro h
    rw [h] at hix
    exact hne (hix.symm.trans hjm)
  have rv := strict_from_succ (fun k => v (idx k)) (rankedSucc v valid)
  by_cases hlt : i < j
  · have hr := rv i j hlt (by omega)
    change v (idx i) < v (idx j) at hr
    rw [hix, hjm] at hr
    exact Nat.ne_of_lt hr
  · have hr := rv j i (by omega) (by omega)
    change v (idx j) < v (idx i) at hr
    rw [hix, hjm] at hr
    exact (Nat.ne_of_lt hr).symm


end FibTotientAllPairs9to601

#print axioms FibTotientAllPairs9to601.block_pairwise_distinct
