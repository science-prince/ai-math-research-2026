import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-
Variant certificate: the Euler totients of all 301 Fibonacci terms F_301,…,F_601
are pairwise distinct. A kernel-verified permutation lists the terms in their
true strict totient order. Checking 300 adjacent links in that order proves
all 45,150 comparisons without computing any full Fibonacci factorization.

The generic interval-bound code is adapted from @para1lel's Apache-2.0 proof
of the adjacent 9…300 step, https://github.com/lefttosolve2/open-math-agents/pull/375561.
The rank permutation, per-edge asymmetric cutoffs, 300-link computation,
transitivity theorem, and application to the registered step are new code.
-/

namespace OMA.Mse1595838_TotientFib_301_601

open Finset

/- Fast linear Fibonacci for kernel evaluation. -/

private def fibFastLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibFastLoop k b (a + b)

private lemma fibFastLoop_eq (k : ℕ) :
    ∀ i a b, a = Nat.fib i → b = Nat.fib (i + 1) → fibFastLoop k a b = Nat.fib (i + k) := by
  induction k with
  | zero => intro i a b ha _; simpa [fibFastLoop] using ha
  | succ k ih =>
    intro i a b ha hb
    change fibFastLoop k b (a + b) = Nat.fib (i + (k + 1))
    rw [ih (i + 1) b (a + b) hb (by rw [ha, hb, Nat.fib_add_two, add_comm])]
    congr 1; omega

private def fibFast (n : ℕ) : ℕ := fibFastLoop n 0 1

private lemma fibFast_eq (n : ℕ) : fibFast n = Nat.fib n := by
  simpa [fibFast] using fibFastLoop_eq n 0 0 1 rfl rfl

/- Strip all powers of a divisor d >= 2 from a positive integer rem. -/

private def stripPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem, acc => (rem, acc)
  | fuel + 1, d, rem, acc =>
    if rem % d = 0 then stripPow fuel d (rem / d) (acc * d)
    else (rem, acc)

private lemma stripPow_spec (fuel d : ℕ) (hd : 2 ≤ d) :
    ∀ rem acc, 0 < rem → rem ≤ fuel →
      let res := stripPow fuel d rem acc
      res.1 * res.2 = rem * acc ∧ 0 < res.1 ∧ ¬ d ∣ res.1 ∧
      ∃ e : ℕ, res.2 = acc * d ^ e := by
  induction fuel with
  | zero =>
    intro rem acc hpos hle
    omega
  | succ fuel ih =>
    intro rem acc hpos hle
    unfold stripPow
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hdvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hpos' : 0 < rem / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
      have hlt' : rem / d < rem := Nat.div_lt_self hpos (by omega)
      have hspec := ih (rem / d) (acc * d) hpos' (by omega)
      rcases hspec with ⟨hmul, hrpos, hndvd, e, he⟩
      refine ⟨?_, hrpos, hndvd, e + 1, ?_⟩
      · calc (stripPow fuel d (rem / d) (acc * d)).1 * (stripPow fuel d (rem / d) (acc * d)).2
            = (rem / d) * (acc * d) := hmul
          _ = (d * (rem / d)) * acc := by ring
          _ = rem * acc := by rw [Nat.mul_div_cancel' hdvd]
      · rw [he]; ring
    · simp only [hdiv, ↓reduceIte]
      refine ⟨trivial, hpos, fun h => hdiv (Nat.mod_eq_zero_of_dvd h), 0, by simp⟩

/- Trial-division loop over d = 2, 3, ..., limit - 1. -/

private def trialLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, rem, num, den => (rem, num, den)
  | steps + 1, d, rem, num, den =>
    if rem % d = 0 then
      let res := stripPow rem d rem 1
      trialLoop steps (d + 1) res.1 (num * (d - 1)) (den * d)
    else
      trialLoop steps (d + 1) rem num den

private lemma trialLoop_spec (steps : ℕ) :
    ∀ d m rem num den, 2 ≤ d → 0 < rem → 0 < den → rem ∣ m →
      Nat.Coprime (m / rem) rem →
      (m / rem).totient * den = (m / rem) * num →
      (∀ q : ℕ, q.Prime → q < d → ¬ q ∣ rem) →
      let out := trialLoop steps d rem num den
      0 < out.1 ∧ 0 < out.2.2 ∧ out.1 ∣ m ∧
      Nat.Coprime (m / out.1) out.1 ∧
      (m / out.1).totient * out.2.2 = (m / out.1) * out.2.1 ∧
      (∀ q : ℕ, q.Prime → q < d + steps → ¬ q ∣ out.1) := by
  induction steps with
  | zero =>
    intro d m rem num den _ hpos hden hdvd hcop htot hrough
    exact ⟨hpos, hden, hdvd, hcop, htot, hrough⟩
  | succ steps ih =>
    intro d m rem num den hd hpos hden hdvd hcop htot hrough
    unfold trialLoop
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hddvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hd_prime : d.Prime := by
        have hmin_p := Nat.minFac_prime (by omega : d ≠ 1)
        have hmin_le := Nat.minFac_le (by omega : 0 < d)
        have hmin_dvd : d.minFac ∣ rem := (Nat.minFac_dvd d).trans hddvd
        have hge : d ≤ d.minFac := by
          by_contra hlt
          exact hrough d.minFac hmin_p (by omega) hmin_dvd
        have heq : d.minFac = d := le_antisymm hmin_le hge
        exact heq ▸ hmin_p
      have hsp := stripPow_spec rem d hd rem 1 hpos le_rfl
      rcases hsp with ⟨hmul, hpos', hndvd, e, he⟩
      rw [mul_one] at hmul
      rw [one_mul] at he
      set rem' := (stripPow rem d rem 1).1
      set pw := (stripPow rem d rem 1).2
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        rw [he, mul_one] at hmul
        rw [← hmul] at hddvd
        exact hndvd hddvd
      have hrem_eq : rem = rem' * d ^ e := by rw [← he, hmul]
      have hdvd' : rem' ∣ m := dvd_trans ⟨d ^ e, hrem_eq⟩ hdvd
      have hdiv_eq : m / rem' = (m / rem) * d ^ e := by
        apply Nat.eq_of_mul_eq_mul_right hpos'
        calc (m / rem') * rem' = m := Nat.div_mul_cancel hdvd'
          _ = (m / rem) * rem := (Nat.div_mul_cancel hdvd).symm
          _ = (m / rem) * (rem' * d ^ e) := by rw [hrem_eq]
          _ = (m / rem) * d ^ e * rem' := by ring
      have hcop_de_rem' : Nat.Coprime (d ^ e) rem' :=
        (hd_prime.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hcop_s_rem' : Nat.Coprime (m / rem) rem' :=
        hcop.coprime_dvd_right ⟨d ^ e, hrem_eq⟩
      have hcop_s_de : Nat.Coprime (m / rem) (d ^ e) :=
        hcop.coprime_dvd_right ⟨rem', by rw [hrem_eq, mul_comm]⟩
      have hcop' : Nat.Coprime (m / rem') rem' := by
        rw [hdiv_eq]
        exact hcop_s_rem'.mul_left hcop_de_rem'
      have htot_de : (d ^ e).totient * d = d ^ e * (d - 1) := by
        rw [Nat.totient_prime_pow hd_prime (by omega)]
        calc d ^ (e - 1) * (d - 1) * d = (d ^ (e - 1) * d) * (d - 1) := by ring
          _ = d ^ ((e - 1) + 1) * (d - 1) := by rw [pow_succ]
          _ = d ^ e * (d - 1) := by rw [Nat.sub_add_cancel he_pos]
      have htot' : (m / rem').totient * (den * d) = (m / rem') * (num * (d - 1)) := by
        rw [hdiv_eq, Nat.totient_mul hcop_s_de]
        calc (m / rem).totient * (d ^ e).totient * (den * d)
            = ((m / rem).totient * den) * ((d ^ e).totient * d) := by ring
          _ = ((m / rem) * num) * (d ^ e * (d - 1)) := by rw [htot, htot_de]
          _ = (m / rem) * d ^ e * (num * (d - 1)) := by ring
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem' := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hndvd hqdvd
        · exact hrough q hqp (by omega) (hqdvd.trans ⟨d ^ e, hrem_eq⟩)
      have hnext := ih (d + 1) m rem' (num * (d - 1)) (den * d) (by omega) hpos' (by positivity) hdvd' hcop' htot' hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext
    · simp only [hdiv, ↓reduceIte]
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hdiv (Nat.mod_eq_zero_of_dvd hqdvd)
        · exact hrough q hqp (by omega) hqdvd
      have hnext := ih (d + 1) m rem num den (by omega) hpos hden hdvd hcop htot hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext

/- Lower bound on totient for B-rough numbers with rem < B ^ (k + 1). -/

private lemma totient_ge_of_rough {rem B k : ℕ} (hB : 2 ≤ B) (hpos : 0 < rem)
    (hrough : ∀ q : ℕ, q.Prime → q < B → ¬ q ∣ rem) (hlt : rem < B ^ (k + 1)) :
    rem * (B - 1) ^ k ≤ rem.totient * B ^ k := by
  have hgeB : ∀ q ∈ rem.primeFactors, B ≤ q := by
    intro q hq
    by_contra hltq
    exact hrough q (Nat.prime_of_mem_primeFactors hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
  have hcard_le : rem.primeFactors.card ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ rem.primeFactors.card := by omega
    have hpow_le : B ^ (k + 1) ≤ ∏ q ∈ rem.primeFactors, q := by
      calc B ^ (k + 1) ≤ B ^ rem.primeFactors.card := Nat.pow_le_pow_right (by omega) hk1
        _ = ∏ _q ∈ rem.primeFactors, B := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ rem.primeFactors, q := Finset.prod_le_prod' (fun q hq => hgeB q hq)
    have hprod_le : ∏ q ∈ rem.primeFactors, q ≤ rem := by
      have hdvd : ∏ q ∈ rem.primeFactors, q ∣ rem := Nat.prod_primeFactors_dvd rem
      exact Nat.le_of_dvd hpos hdvd
    omega
  have htot_eq := Nat.totient_mul_prod_primeFactors rem
  -- htot_eq : rem.totient * ∏ p ∈ rem.primeFactors, p = rem * ∏ p ∈ rem.primeFactors, (p - 1)
  have hprod_pos : 0 < ∏ q ∈ rem.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  have hterm : (B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q ≤
      B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hqB : B ≤ q := hgeB q hq
    zify [show 1 ≤ B by omega, show 1 ≤ q by omega]
    nlinarith
  have htail : (B - 1) ^ (k - rem.primeFactors.card) ≤ B ^ (k - rem.primeFactors.card) :=
    Nat.pow_le_pow_left (by omega) _
  have hfull : (rem * (B - 1) ^ k) * ∏ q ∈ rem.primeFactors, q ≤
      (rem.totient * B ^ k) * ∏ q ∈ rem.primeFactors, q := by
    have hk_eq : k = rem.primeFactors.card + (k - rem.primeFactors.card) := (Nat.add_sub_of_le hcard_le).symm
    conv_lhs => rw [hk_eq, pow_add]
    conv_rhs => rw [hk_eq, pow_add]
    calc rem * ((B - 1) ^ rem.primeFactors.card * (B - 1) ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q
        = rem * ((B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q) *
            (B - 1) ^ (k - rem.primeFactors.card) := by ring
      _ ≤ rem * (B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1)) *
            B ^ (k - rem.primeFactors.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left rem hterm) htail
      _ = (rem * ∏ q ∈ rem.primeFactors, (q - 1)) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by ring
      _ = (rem.totient * ∏ q ∈ rem.primeFactors, q) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by rw [← htot_eq]
      _ = rem.totient * (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q := by ring
  exact Nat.le_of_mul_le_mul_right hfull hprod_pos

/- Count minimal k such that rem < B ^ (k + 1). -/

private def countPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, rem, B, pw =>
    if rem < pw then 0
    else 1 + countPowAux fuel rem B (pw * B)

private lemma countPowAux_spec (fuel rem B : ℕ) (hB : 2 ≤ B) :
    ∀ pw, 0 < pw → rem < pw * B ^ fuel →
      rem < pw * B ^ (countPowAux fuel rem B pw) := by
  induction fuel with
  | zero =>
    intro pw _ hlt
    simpa [countPowAux] using hlt
  | succ fuel ih =>
    intro pw hpw hlt
    unfold countPowAux
    by_cases h : rem < pw
    · simp only [h, ↓reduceIte, pow_zero, mul_one]
    · simp only [h, ↓reduceIte]
      have hpw' : 0 < pw * B := by positivity
      have hlt' : rem < (pw * B) * B ^ fuel := by
        calc rem < pw * B ^ (fuel + 1) := hlt
          _ = (pw * B) * B ^ fuel := by rw [pow_succ']; ring
      have hrec := ih (pw * B) hpw' hlt'
      calc rem < (pw * B) * B ^ countPowAux fuel rem B (pw * B) := hrec
        _ = pw * B ^ (1 + countPowAux fuel rem B (pw * B)) := by rw [add_comm, pow_succ']; ring

private def countPow (rem B : ℕ) : ℕ := countPowAux (Nat.log2 rem + 1) rem B B

private lemma countPow_spec (rem B : ℕ) (hB : 2 ≤ B) :
    rem < B ^ (countPow rem B + 1) := by
  have hlog : rem < 2 ^ (Nat.log2 rem + 1) := by
    by_cases h0 : rem = 0
    · subst h0; decide
    · exact Nat.lt_log2_self
  have hlt : rem < B * B ^ (Nat.log2 rem + 1) := by
    have h1 : 2 ^ (Nat.log2 rem + 1) ≤ B ^ (Nat.log2 rem + 1) := Nat.pow_le_pow_left hB _
    have h2 : B ^ (Nat.log2 rem + 1) ≤ B * B ^ (Nat.log2 rem + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h := countPowAux_spec (Nat.log2 rem + 1) rem B hB B (by omega) hlt
  calc rem < B * B ^ countPow rem B := h
    _ = B ^ (countPow rem B + 1) := by rw [pow_succ']

/- Combined interval bounds for m.totient from trial division up to B. -/

private def totBounds (m B : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (rem, num, den) := trialLoop (B - 2) 2 m 1 1
  let k := countPow rem B
  (m * num * (B - 1) ^ k, den * B ^ k, m * num, den)

private lemma totBounds_spec {m B : ℕ} (hm : 0 < m) (hB : 2 ≤ B) :
    let (ln, ld, un, ud) := totBounds m B
    ln ≤ m.totient * ld ∧ m.totient * ud ≤ un ∧ 0 < ld ∧ 0 < ud := by
  have htr := trialLoop_spec (B - 2) 2 m m 1 1 le_rfl hm one_pos dvd_rfl
    (by rw [Nat.div_self hm]; exact Nat.coprime_one_left m)
    (by rw [Nat.div_self hm]; simp)
    (fun q hqp hqlt => absurd hqlt (not_lt.mpr hqp.two_le))
  have hstep : 2 + (B - 2) = B := by omega
  rw [hstep] at htr
  rcases htr with ⟨hrem_pos, hden_pos, hrem_dvd, hcop, htot, hrough⟩
  set out := trialLoop (B - 2) 2 m 1 1
  set rem := out.1
  set num := out.2.1
  set den := out.2.2
  set k := countPow rem B
  have hm_eq : m = (m / rem) * rem := (Nat.div_mul_cancel hrem_dvd).symm
  have hmtot : m.totient = (m / rem).totient * rem.totient := by
    conv_lhs => rw [hm_eq]
    exact Nat.totient_mul hcop
  have hub : m.totient * den ≤ m * num := by
    rw [hmtot]
    calc (m / rem).totient * rem.totient * den
        = ((m / rem).totient * den) * rem.totient := by ring
      _ = ((m / rem) * num) * rem.totient := by rw [htot]
      _ ≤ ((m / rem) * num) * rem := Nat.mul_le_mul_left _ (Nat.totient_le rem)
      _ = ((m / rem) * rem) * num := by ring
      _ = m * num := by rw [← hm_eq]
  have hlb_rem := totient_ge_of_rough hB hrem_pos hrough (countPow_spec rem B hB)
  have hlb : m * num * (B - 1) ^ k ≤ m.totient * (den * B ^ k) := by
    rw [hmtot]
    calc m * num * (B - 1) ^ k
        = ((m / rem) * rem) * num * (B - 1) ^ k := by rw [← hm_eq]
      _ = ((m / rem) * num) * (rem * (B - 1) ^ k) := by ring
      _ ≤ ((m / rem) * num) * (rem.totient * B ^ k) := Nat.mul_le_mul_left _ hlb_rem
      _ = ((m / rem).totient * den) * (rem.totient * B ^ k) := by rw [← htot]
      _ = (m / rem).totient * rem.totient * (den * B ^ k) := by ring
  exact ⟨hlb, hub, Nat.mul_pos hden_pos (pow_pos (by omega) k), hden_pos⟩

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
private def boundsValid (v : Nat → Nat) : Prop :=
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
private theorem block_pairwise_distinct (v : Nat → Nat) (valid : boundsValid v)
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



private theorem phi_boundsValid : boundsValid (fun n => (Nat.fib n).totient) := by
  intro n B hlo _ hB
  rw [fibFast_eq]
  have hf : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hb := totBounds_spec hf hB
  generalize hQ : totBounds (Nat.fib n) B = Q at hb ⊢
  rcases Q with ⟨ln, ld, un, ud⟩
  exact ⟨hb.1, hb.2.1⟩

/-- Every two different indices in `[301,601]` have distinct Fibonacci totients. -/
theorem fib_totients_pairwise (n m : ℕ)
    (hn₀ : 301 ≤ n) (hn₁ : n ≤ 601) (hm₀ : 301 ≤ m) (hm₁ : m ≤ 601)
    (hne : n ≠ m) :
    (Nat.fib n).totient ≠ (Nat.fib m).totient :=
  block_pairwise_distinct _ phi_boundsValid n m hn₀ hn₁ hm₀ hm₁ hne

end OMA.Mse1595838_TotientFib_301_601

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n p hlo hhi h8 hnp hn2 hp hp5 hndvd hdiv hmod14 hmod23 hle ht hcard hcard3 hcard4
  exact OMA.Mse1595838_TotientFib_301_601.fib_totients_pairwise n (n + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
