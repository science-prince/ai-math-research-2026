import Lean.Elab.Tactic.Omega
/-
Strict arithmetic certificate for the complete Fibonacci-totient block [301,601].
This import-minimal file checks rank permutation, exactly 300 neighbors, and
pairwise injectivity of a function satisfying the stated sound interval bounds.
It does not define or audit Mathlib's Nat.totient; that adapter is separate.
Generic computation adapted from @para1lel PR #375561 (Apache-2.0).
-/

namespace FibTotientAllPairs301to601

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
  [301, 303, 302, 304, 306, 305, 308, 307, 309, 312,
   310, 311, 315, 313, 314, 316, 318, 317, 320, 319,
   321, 324, 322, 323, 325, 327, 326, 328, 330, 329,
   331, 332, 333, 336, 334, 335, 337, 339, 338, 340,
   342, 341, 343, 344, 345, 348, 346, 347, 349, 350,
   351, 352, 354, 353, 355, 356, 357, 360, 358, 359,
   361, 363, 362, 364, 365, 366, 368, 367, 369, 370,
   372, 371, 373, 375, 374, 376, 378, 377, 380, 379,
   381, 384, 382, 383, 385, 387, 386, 388, 390, 389,
   392, 391, 393, 396, 394, 395, 397, 399, 398, 400,
   402, 401, 405, 403, 404, 408, 406, 407, 409, 410,
   411, 412, 414, 413, 415, 416, 417, 420, 418, 419,
   421, 423, 422, 424, 425, 426, 427, 428, 429, 432,
   430, 431, 433, 435, 434, 436, 438, 437, 440, 439,
   441, 444, 442, 443, 445, 447, 446, 448, 450, 449,
   451, 452, 453, 456, 454, 455, 457, 459, 458, 460,
   462, 461, 464, 463, 465, 468, 466, 467, 469, 470,
   471, 472, 474, 473, 475, 476, 477, 480, 478, 479,
   481, 483, 482, 484, 486, 485, 488, 487, 489, 490,
   492, 491, 495, 493, 494, 496, 498, 497, 500, 499,
   501, 504, 502, 503, 505, 507, 506, 508, 510, 509,
   512, 511, 513, 516, 514, 515, 517, 519, 518, 520,
   522, 521, 525, 523, 524, 528, 526, 527, 529, 530,
   531, 532, 534, 533, 535, 536, 537, 540, 538, 539,
   541, 543, 542, 544, 546, 545, 547, 548, 549, 550,
   552, 551, 553, 555, 554, 556, 558, 557, 560, 559,
   561, 564, 562, 563, 565, 567, 566, 568, 570, 569,
   571, 572, 573, 576, 574, 575, 577, 579, 578, 580,
   582, 581, 584, 585, 583, 588, 586, 587, 589, 590,
   591, 592, 594, 593, 595, 596, 597, 600, 598, 599,
   601]

private def neighborSchedule : List (Nat × Nat) :=
  [(14, 98), (1, 158), (0, 98), (2, 62), (22, 254), (0, 46), (46, 382), (0, 126), (1, 46), (126, 748),
   (4, 62), (0, 46), (62, 254), (0, 78), (0, 78), (2, 62), (1, 158), (0, 78), (10, 98), (0, 126),
   (1, 46), (62, 198), (0, 78), (0, 62), (4, 78), (1, 158), (0, 98), (6, 78), (10, 78), (0, 46),
   (0, 382), (2, 254), (1, 62), (14, 98), (0, 126), (0, 46), (0, 126), (1, 158), (0, 158), (10, 46),
   (46, 98), (0, 46), (98, 1998), (6, 318), (1, 46), (2, 254), (0, 78), (0, 46), (0, 1498), (78, 198),
   (1, 78), (2, 62), (1, 158), (0, 62), (4, 126), (2, 318), (14, 78), (6, 78), (0, 98), (0, 46),
   (0, 158), (1, 198), (0, 98), (2, 62), (4, 2998), (1, 46), (46, 318), (0, 198), (1, 62), (10, 198),
   (2, 78), (14, 46), (0, 998), (4, 98), (0, 98), (6, 78), (22, 98), (0, 62), (10, 158), (0, 158),
   (1, 62), (6, 126), (0, 98), (0, 78), (4, 98), (22, 158), (0, 78), (2, 126), (10, 78), (0, 62),
   (30, 198), (0, 158), (1, 62), (22, 158), (0, 158), (4, 46), (0, 254), (14, 158), (0, 1498), (6, 46),
   (1, 198), (0, 62), (62, 748), (0, 498), (2, 46), (22, 198), (14, 78), (0, 62), (0, 254), (10, 318),
   (1, 62), (2, 78), (22, 158), (14, 62), (4, 318), (6, 126), (1, 78), (10, 98), (0, 98), (0, 62),
   (0, 198), (22, 158), (0, 126), (6, 62), (4, 2998), (1, 62), (14, 254), (2, 254), (1, 62), (46, 254),
   (10, 62), (0, 62), (0, 1498), (4, 158), (14, 78), (2, 78), (1, 254), (0, 98), (10, 126), (0, 318),
   (14, 46), (2, 318), (0, 98), (0, 78), (4, 98), (1, 198), (0, 158), (14, 98), (22, 78), (0, 62),
   (0, 498), (2, 254), (1, 62), (6, 158), (0, 254), (4, 46), (0, 254), (22, 158), (0, 198), (10, 62),
   (14, 158), (0, 62), (46, 382), (0, 1498), (4, 46), (22, 198), (0, 126), (0, 62), (14, 198), (10, 382),
   (1, 98), (2, 78), (1, 254), (0, 78), (4, 254), (14, 198), (22, 98), (6, 98), (0, 126), (0, 62),
   (0, 254), (14, 158), (0, 98), (2, 98), (22, 382), (0, 62), (6, 498), (0, 198), (1, 78), (30, 158),
   (2, 98), (0, 62), (198, 748), (0, 126), (0, 126), (6, 78), (1, 318), (0, 78), (10, 198), (0, 198),
   (1, 98), (22, 98), (0, 126), (0, 78), (4, 126), (1, 254), (0, 98), (2, 158), (30, 98), (0, 78),
   (126, 1498), (14, 198), (1, 62), (2, 318), (0, 198), (0, 62), (0, 198), (1, 498), (78, 254), (6, 62),
   (22, 158), (0, 78), (62, 748), (0, 748), (2, 62), (22, 158), (0, 126), (0, 62), (0, 318), (10, 998),
   (1, 98), (14, 78), (1, 254), (0, 78), (4, 318), (6, 158), (1, 98), (22, 98), (0, 158), (14, 62),
   (0, 198), (1, 254), (0, 158), (2, 98), (78, 382), (4, 62), (0, 748), (2, 382), (1, 78), (748, 14998),
   (6, 78), (0, 78), (14, 498), (4, 126), (0, 126), (2, 126), (22, 158), (0, 126), (14, 126), (0, 198),
   (1, 62), (2, 382), (0, 126), (0, 98), (4, 158), (22, 158), (0, 158), (6, 126), (10, 126), (0, 78),
   (0, 1498), (2, 254), (1, 98), (22, 158), (14, 158), (4, 62), (0, 198), (1, 254), (0, 254), (4, 78),
   (1, 382), (0, 78), (6, 998), (62, 1998), (0, 62), (14, 254), (0, 126), (0, 78), (0, 318), (10, 498),
   (1, 126), (6, 98), (22, 198), (0, 98), (14, 158), (2, 318), (1, 126), (22, 98), (0, 126), (0, 78)]

private def idx (i : Nat) : Nat := totientRank.getD i 0

private def bx (i : Nat) : Nat := 2 + (neighborSchedule.getD i (0, 0)).1
private def by' (i : Nat) : Nat := 2 + (neighborSchedule.getD i (0, 0)).2

private def beforeAt (n m B C : Nat) : Bool :=
  let (_, _, u, ud) := totBounds (fibFast n) B
  let (l, ld, _, _) := totBounds (fibFast m) C
  decide (u * ld < l * ud)

private def edge (i : Nat) : Bool := beforeAt (idx i) (idx (i + 1)) (bx i) (by' i)

private theorem edgeBatch0 : (List.range' 0 25).all edge = true := by
  decide +kernel

private theorem edgeBatch25 : (List.range' 25 25).all edge = true := by
  decide +kernel

private theorem edgeBatch50 : (List.range' 50 25).all edge = true := by
  decide +kernel

private theorem edgeBatch75 : (List.range' 75 25).all edge = true := by
  decide +kernel

private theorem edgeBatch100 : (List.range' 100 25).all edge = true := by
  decide +kernel

private theorem edgeBatch125 : (List.range' 125 25).all edge = true := by
  decide +kernel

private theorem edgeBatch150 : (List.range' 150 25).all edge = true := by
  decide +kernel

private theorem edgeBatch175 : (List.range' 175 25).all edge = true := by
  decide +kernel

private theorem edgeBatch200 : (List.range' 200 25).all edge = true := by
  decide +kernel

private theorem edgeBatch225 : (List.range' 225 25).all edge = true := by
  decide +kernel

private theorem edgeBatch250 : (List.range' 250 25).all edge = true := by
  decide +kernel

private theorem edgeBatch275 : (List.range' 275 25).all edge = true := by
  decide +kernel

private theorem order_len : totientRank.length = 301 := by decide +kernel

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

private theorem order_perm : totientRank.Perm (List.range' 301 301) := by
  have hs : sortIndices totientRank = List.range' 301 301 := by
    decide +kernel
  have hp := sortIndices_perm totientRank
  rw [hs] at hp
  exact hp.symm

private theorem edgeAll (i : Nat) (h : i < 300) : edge i = true := by
  have edgeChunk {start : Nat} (hl : start ≤ i) (hh : i < start + 25)
      (ok : (List.range' start 25).all edge = true) : edge i = true :=
    List.all_eq_true.mp ok i (List.mem_range'.mpr ⟨i - start, by omega, by omega⟩)
  by_cases h0 : i < 25
  · exact edgeChunk (by omega) h0 edgeBatch0
  by_cases h1 : i < 50
  · exact edgeChunk (by omega) h1 edgeBatch25
  by_cases h2 : i < 75
  · exact edgeChunk (by omega) h2 edgeBatch50
  by_cases h3 : i < 100
  · exact edgeChunk (by omega) h3 edgeBatch75
  by_cases h4 : i < 125
  · exact edgeChunk (by omega) h4 edgeBatch100
  by_cases h5 : i < 150
  · exact edgeChunk (by omega) h5 edgeBatch125
  by_cases h6 : i < 175
  · exact edgeChunk (by omega) h6 edgeBatch150
  by_cases h7 : i < 200
  · exact edgeChunk (by omega) h7 edgeBatch175
  by_cases h8 : i < 225
  · exact edgeChunk (by omega) h8 edgeBatch200
  by_cases h9 : i < 250
  · exact edgeChunk (by omega) h9 edgeBatch225
  by_cases h10 : i < 275
  · exact edgeChunk (by omega) h10 edgeBatch250
  exact edgeChunk (by omega) h edgeBatch275

private theorem getD_eq_index {i : Nat} (h : i < totientRank.length) : idx i = totientRank[i] := by
  rw [idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem idx_bound (i : Nat) (hi : i < 301) :
    301 ≤ idx i ∧ idx i ≤ 601 := by
  have hi' : i < totientRank.length := by rw [order_len]; exact hi
  have hm : idx i ∈ totientRank := by
    rw [getD_eq_index hi']
    exact List.getElem_mem hi'
  rcases List.mem_range'.mp (order_perm.mem_iff.mp hm) with ⟨j, hj, hx⟩
  simp only [Nat.one_mul] at hx
  omega

/-- The exact integer intervals are sound for the sequence of values (v). -/
def boundsValid (v : Nat → Nat) : Prop :=
  ∀ i B : Nat, 301 ≤ i → i ≤ 601 → 2 ≤ B →
    let (ln, ld, un, ud) := totBounds (fibFast i) B
    ln ≤ v i * ld ∧ v i * ud ≤ un

private theorem beforeAt_sound {v : Nat → Nat} (h : boundsValid v) (x y B C : Nat)
    (hx₀ : 301 ≤ x) (hx₁ : x ≤ 601) (hy₀ : 301 ≤ y) (hy₁ : y ≤ 601)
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
    (hi : i < 300) : v (idx i) < v (idx (i + 1)) := by
  have hx := idx_bound i (by omega)
  have hy := idx_bound (i + 1) (by omega)
  exact beforeAt_sound valid (idx i) (idx (i + 1)) (bx i) (by' i)
    hx.1 hx.2 hy.1 hy.2 (Nat.le_add_right 2 _) (Nat.le_add_right 2 _) (edgeAll i hi)

private theorem strict_from_succ (v : Nat → Nat)
    (hs : ∀ i : Nat, i < 300 → v i < v (i + 1))
    (i j : Nat) (hij : i < j) (hj : j ≤ 300) : v i < v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := hs j (by omega)
    by_cases heq : i = j
    · rw [heq]
      exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

/-- All 45,150 unordered pairs in the 301-element block are distinct when
the certified bounds are sound for the numerical function (v). -/
theorem block_pairwise_distinct (v : Nat → Nat) (valid : boundsValid v)
    (n m : Nat) (hn₀ : 301 ≤ n) (hn₁ : n ≤ 601) (hm₀ : 301 ≤ m) (hm₁ : m ≤ 601)
    (hne : n ≠ m) : v n ≠ v m := by
  have hnm : n ∈ totientRank :=
    order_perm.mem_iff.mpr (List.mem_range'.mpr ⟨n - 301, by omega, by omega⟩)
  have hmm : m ∈ totientRank :=
    order_perm.mem_iff.mpr (List.mem_range'.mpr ⟨m - 301, by omega, by omega⟩)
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


end FibTotientAllPairs301to601

#print axioms FibTotientAllPairs301to601.block_pairwise_distinct
