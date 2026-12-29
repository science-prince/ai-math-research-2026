import Lean.Elab.Tactic.Omega
/-
Exact adjacent Fibonacci Euler-totient interval certificate, 301 ≤ n ≤ 600.
Computational definitions adapted from the adjacent [9,300] proof by @para1lel
(Left to Solve PR #375561, Apache-2.0), with a new cutoff table and kernel shards.
This core-only artifact checks exact integer inequalities, not the Mathlib
totient-bound interpretation or the official theorem; see the stock proof.
-/

namespace FibTotient301to600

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

private def separatedAt (n B : Nat) : Bool :=
  let (l1n, l1d, u1n, u1d) := totBounds (fibFast n) B
  let (l2n, l2d, u2n, u2d) := totBounds (fibFast (n + 1)) B
  decide (u1n * l2d < l2n * u1d ∨ u2n * l1d < l1n * u2d)

private def cutoffExtra (n : Nat) : Nat :=
  if [365, 425].contains n then 4936
  else if [343, 349, 511, 571].contains n then 1936
  else if [523, 530, 547, 583, 584].contains n then 936
  else if [403, 451, 487, 518, 590].contains n then 436
  else if [307, 331, 344, 367, 410, 415, 463, 464, 470, 485, 497, 524, 529, 535, 545, 548, 581, 596].contains n then 320
  else if [305, 332, 356, 404, 409, 427, 428, 437, 452, 454, 506, 533, 542, 572, 578, 589].contains n then 192
  else if [302, 317, 326, 338, 350, 353, 362, 386, 391, 394, 401, 413, 422, 446, 458, 461, 469, 473, 475, 476, 482, 488, 499, 512, 514, 517, 519, 521, 536, 538, 557, 566, 574, 579, 593, 595].contains n then 136
  else if [334, 355, 368, 379, 398, 399, 416, 433, 434, 466, 478, 481, 493, 494, 502, 515, 526, 541, 553, 554, 559, 562, 577, 586, 591, 598].contains n then 64
  else if [308, 313, 319, 329, 337, 339, 341, 346, 358, 361, 371, 373, 374, 377, 380, 382, 389, 392, 395, 397, 406, 418, 421, 423, 439, 440, 442, 443, 445, 447, 449, 455, 457, 459, 467, 471, 483, 484, 489, 491, 500, 505, 507, 508, 509, 527, 531, 534, 543, 544, 549, 550, 551, 556, 560, 563, 565, 567, 569, 575, 587, 592, 594].contains n then 36
  else 0

private def cutoff (n : Nat) : Nat := 64 + cutoffExtra n

private theorem batch301 : (List.range' 301 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch326 : (List.range' 326 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch351 : (List.range' 351 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch376 : (List.range' 376 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch401 : (List.range' 401 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch426 : (List.range' 426 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch451 : (List.range' 451 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch476 : (List.range' 476 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch501 : (List.range' 501 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch526 : (List.range' 526 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch551 : (List.range' 551 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem batch576 : (List.range' 576 25).all (fun n => separatedAt n (cutoff n)) = true := by
  decide +kernel

private theorem cutoff_lower (n : Nat) : 2 ≤ cutoff n :=
  Nat.le_trans (by decide : 2 ≤ 64) (Nat.le_add_right 64 (cutoffExtra n))

theorem all_separated (n : Nat) (hn₀ : 300 < n) (hn₁ : n ≤ 600) :
    separatedAt n (cutoff n) = true := by
  have batch {a : Nat} (hlo : a ≤ n) (hhi : n < a + 25)
      (h : (List.range' a 25).all (fun n => separatedAt n (cutoff n)) = true) :
      separatedAt n (cutoff n) = true :=
    List.all_eq_true.mp h n (List.mem_range'.mpr ⟨n - a, by omega, by omega⟩)
  by_cases h0 : n < 326
  · exact batch (by omega) h0 batch301
  by_cases h1 : n < 351
  · exact batch (by omega) h1 batch326
  by_cases h2 : n < 376
  · exact batch (by omega) h2 batch351
  by_cases h3 : n < 401
  · exact batch (by omega) h3 batch376
  by_cases h4 : n < 426
  · exact batch (by omega) h4 batch401
  by_cases h5 : n < 451
  · exact batch (by omega) h5 batch426
  by_cases h6 : n < 476
  · exact batch (by omega) h6 batch451
  by_cases h7 : n < 501
  · exact batch (by omega) h7 batch476
  by_cases h8 : n < 526
  · exact batch (by omega) h8 batch501
  by_cases h9 : n < 551
  · exact batch (by omega) h9 batch526
  by_cases h10 : n < 576
  · exact batch (by omega) h10 batch551
  exact batch (by omega) (by omega) batch576

end FibTotient301to600

#print axioms FibTotient301to600.all_separated
