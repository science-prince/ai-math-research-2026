import OMAReductions.R_oeis_a261308_R2

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction `oeis-a261308.R2.H1.R1`: Exact Landing Obstructions, Certified Reset Advancement, and Exponential Jump-Count Bound

This reduction of `OMA.R_oeis_a261308_R2.H1` establishes four structural obstructions on any
direct zero landing (`a (k + 1) = 0` at a nonunit decrement `1 < Nat.gcd (a k) (8 * k + 7)`)
in a reset interval starting at `r ≥ 188`:

1. **Certified reset advancement (`188 → 1682 → 15020 → 134504 → 1210544`)**: we certify the
   exact trajectories of the next four reset intervals of A261308 (`188 → 1682`, `1682 → 15020`,
   `15020 → 134504`, `134504 → 1210544`), showing that each terminates via a prime unit run
   (hence with `Nat.gcd (a k) (8 * k + 7) = 1` at the zero landing). Consequently any `(r, k)`
   satisfying `R2.H1` must satisfy `1210544 ≤ r`.
2. **Exact landing arithmetic, divisibility, and coprimality**: at any direct zero landing
   `a (k + 1) = 0` with `1 < Nat.gcd (a k) (8 * k + 7)`, we prove `a k = Nat.gcd (a k) (8 * k + 7)`,
   `a k ∣ 8 * k + 7`, `a k % 2 = 1`, `3 ≤ a k`, `Nat.gcd (a k) (8 * (k + 1) + 7) = 1`,
   `3 * a k ≤ 8 * k + 7`, and `11 * k ≤ 59 * r + 49`.
3. **Exponential jump-count obstruction**: tracking the linear residue `I(n) = 8 * n + 7 - a n`
   and total drop `B(n) = (8 * r + 7) - a n` across nonunit jumps, we prove that every post-jump
   state with `J` nonunit decrements satisfies
   `(8 * n + 7) + 2 * 2 ^ J + 18 * Q ≤ a n + 18 * 2 ^ J * Q + 10` and
   `(8 * r + 7) + 2 * 2 ^ J + (8 * J + 18) * Q ≤ a n + 18 * 2 ^ J * Q + 2`,
   where `Q = Nat.sqrt (9 * (8 * r + 7) + 8)`. Using the parity-sharpened final-jump bound
   `2 * a k ≤ (8 * k + 7) - a k`, any direct zero landing satisfies
   `2 * (8 * r + 7) + 3 * 2 ^ J + (16 * J + 27) * Q ≤ 27 * 2 ^ J * Q + 3`.
   Combined with `1210544 ≤ r`, this unconditionally forces `7 ≤ J` (at least 7 nonunit
   decrements in `(r, k]`).
4. **Small vs. large final-jump split (`H1` and `H2`)**: the remaining cases for `r ≥ 1210544`
   are split into small final landings `a k ≤ Nat.sqrt (8 * (k + a k) + 7)` (`H1`) and large
   final landings `Nat.sqrt (8 * (k + a k) + 7) < a k` (`H2`), where `H2` additionally carries
   the small-cofactor bound `(8 * k + 7) / a k + 8 ≤ Nat.sqrt (8 * (k + a k) + 7)`.
-/

namespace OMA.R_oeis_a261308_R2_H1_R1

open OMA.S_oeis_a261308

private lemma a_step_zero {n : ℕ} (hn : 1 ≤ n) (ha : a n = 0) :
    a (n + 1) = 8 * n + 7 := by
  have hne : n ≠ 0 := by omega
  simp only [a, hne, ↓reduceIte, ha, Nat.gcd_zero_left]
  omega

private lemma a_step_pos {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (8 * n + 7) := by
  have hne : n ≠ 0 := by omega
  have hle : Nat.gcd (a n) (8 * n + 7) ≤ a n := Nat.gcd_le_left _ ha
  simp only [a, hne, ↓reduceIte]
  omega

private lemma step_pos_val {n v : ℕ} (g : ℕ) (hn : 1 ≤ n) (hav : a n = v) (hv : 0 < v)
    (hg : Nat.gcd v (8 * n + 7) = g) : a (n + 1) = v - g := by
  have h := a_step_pos hn (by omega)
  rw [hav, hg] at h
  exact h

private lemma gcd_pos (n : ℕ) : 0 < Nat.gcd (a n) (8 * n + 7) :=
  Nat.gcd_pos_of_pos_right _ (by omega)

private lemma gcd_odd (n : ℕ) : Nat.gcd (a n) (8 * n + 7) % 2 = 1 := by
  have hdvd : Nat.gcd (a n) (8 * n + 7) ∣ 8 * n + 7 := Nat.gcd_dvd_right _ _
  rcases hdvd with ⟨q, hq⟩
  have hmod : (8 * n + 7) % 2 = (Nat.gcd (a n) (8 * n + 7) * q) % 2 := congrArg (· % 2) hq
  rw [Nat.mul_mod] at hmod
  have : (8 * n + 7) % 2 = 1 := by omega
  rw [this] at hmod
  by_cases h0 : Nat.gcd (a n) (8 * n + 7) % 2 = 0
  · rw [h0] at hmod; simp at hmod
  · omega

private lemma gcd_eq_gcd_cand (n : ℕ) :
    Nat.gcd (a n) (8 * n + 7) = Nat.gcd (a n) (8 * (n + a n) + 7) := by
  have h : 8 * (n + a n) + 7 = (8 * n + 7) + 8 * a n := by ring
  rw [h, Nat.gcd_add_mul_right_right]

private lemma cand_step {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a n) :
    (8 * (n + 1 + a (n + 1)) + 7) + 8 * (Nat.gcd (a n) (8 * n + 7) - 1) =
      8 * (n + a n) + 7 := by
  have hstep := a_step_pos hn ha
  have hle : Nat.gcd (a n) (8 * n + 7) ≤ a n := Nat.gcd_le_left _ ha
  have hpos := gcd_pos n
  omega

private lemma a_le_reset {r m : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrm : r < m)
    (hpos : ∀ j, r < j → j < m → 0 < a j) :
    a m ≤ 8 * r + 7 := by
  induction m, hrm using Nat.le_induction with
  | base =>
    change a (r + 1) ≤ 8 * r + 7
    rw [a_step_zero hr har]
  | succ k hrk ih =>
    have hak : 0 < a k := hpos k hrk (by omega)
    have hstep := a_step_pos (by omega : 1 ≤ k) hak
    have hih := ih (fun j h1 h2 => hpos j h1 (by omega))
    omega

private lemma cand_le_initial {r m : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrm : r < m)
    (hpos : ∀ j, r < j → j < m → 0 < a j) :
    8 * (m + a m) + 7 ≤ 9 * (8 * r + 7) + 8 := by
  induction m, hrm using Nat.le_induction with
  | base =>
    change 8 * (r + 1 + a (r + 1)) + 7 ≤ 9 * (8 * r + 7) + 8
    rw [a_step_zero hr har]
    omega
  | succ k hrk ih =>
    have hak : 0 < a k := hpos k hrk (by omega)
    have hstep := cand_step (by omega : 1 ≤ k) hak
    have hih := ih (fun j h1 h2 => hpos j h1 (by omega))
    omega

private lemma unit_run_eq {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hpos : ∀ j, m ≤ j → j < k → 0 < a j)
    (hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1) :
    a k + (k - m) = a m ∧ 8 * (k + a k) + 7 = 8 * (m + a m) + 7 := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hpos' : ∀ j, m ≤ j → j < k → 0 < a j := fun j h1 h2 => hpos j h1 (by omega)
    have hunit' : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1 :=
      fun j h1 h2 => hunit j h1 (by omega)
    obtain ⟨ha_eq, hc_eq⟩ := ih hpos' hunit'
    have hak : 0 < a k := hpos k hmk (by omega)
    have hgk : Nat.gcd (a k) (8 * k + 7) = 1 := hunit k hmk (by omega)
    have hstep := a_step_pos (by omega : 1 ≤ k) hak
    rw [hgk] at hstep
    omega

private lemma unit_run_le_minFac {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hpos : ∀ j, m ≤ j → j < k → 0 < a j)
    (hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1)
    (hq : 1 < (8 * (m + a m) + 7).minFac) :
    k - m ≤ (8 * (m + a m) + 7).minFac - 1 := by
  set D := 8 * (m + a m) + 7
  set q := D.minFac
  by_contra hlt
  have hge : q ≤ k - m := by omega
  set i := a m % q
  have hi_lt : i < q := Nat.mod_lt _ (by omega)
  set j := m + i
  have hmj : m ≤ j := by omega
  have hjk : j < k := by omega
  obtain ⟨ha_j, hc_j⟩ := unit_run_eq hm hmj
    (fun t h1 h2 => hpos t h1 (by omega))
    (fun t h1 h2 => hunit t h1 (by omega))
  have haj_eq : a j = a m - i := by omega
  have hq_aj : q ∣ a j := by
    rw [haj_eq]
    have hdiv : a m = q * (a m / q) + i := (Nat.div_add_mod (a m) q).symm
    exact ⟨a m / q, by omega⟩
  have hq_cj : q ∣ 8 * (j + a j) + 7 := by
    rw [hc_j]
    exact Nat.minFac_dvd D
  have hq_gcd : q ∣ Nat.gcd (a j) (8 * j + 7) := by
    rw [gcd_eq_gcd_cand j]
    exact Nat.dvd_gcd hq_aj hq_cj
  have h1 : Nat.gcd (a j) (8 * j + 7) = 1 := hunit j hmj hjk
  rw [h1] at hq_gcd
  have : q ≤ 1 := Nat.le_of_dvd (by omega) hq_gcd
  omega

private lemma prime_unit_run {m v N : ℕ} (hm : 1 ≤ m) (hav : a m = v) (hv : 0 < v)
    (hN : m + v = N) (hp : (8 * N + 7).Prime) :
    (∀ i, i ≤ v → a (m + i) = v - i) ∧
    a N = 0 ∧
    (∀ n, m ≤ n → n < N → 0 < a n) ∧
    Nat.gcd (a (N - 1)) (8 * (N - 1) + 7) = 1 := by
  have hlin : ∀ i, i ≤ v → a (m + i) = v - i := by
    intro i hi
    induction i with
    | zero => simpa using hav
    | succ i ih =>
      have hai : a (m + i) = v - i := ih (by omega)
      have hpos : 0 < a (m + i) := by omega
      have hcand : 8 * ((m + i) + a (m + i)) + 7 = 8 * N + 7 := by omega
      have hgcd : Nat.gcd (a (m + i)) (8 * (m + i) + 7) = 1 := by
        rw [gcd_eq_gcd_cand (m + i), hcand, Nat.gcd_comm]
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hstep := a_step_pos (by omega : 1 ≤ m + i) hpos
      rw [hgcd, hai] at hstep
      omega
  refine ⟨hlin, ?_, ?_, ?_⟩
  · have h := hlin v (le_refl v)
    rw [hN] at h
    omega
  · intro n h1 h2
    have := hlin (n - m) (by omega)
    have hEq : m + (n - m) = n := by omega
    rw [hEq] at this
    omega
  · have hlast := hlin (v - 1) (by omega)
    have hEq : m + (v - 1) = N - 1 := by omega
    rw [hEq] at hlast
    have h1 : a (N - 1) = 1 := by omega
    rw [h1]
    exact Nat.gcd_one_left _

private lemma semiprime_unit_run {m v L p q : ℕ} (hm : 1 ≤ m) (hav : a m = v) (hL : L < v)
    (hp : p.Prime) (hq : q.Prime) (hD : 8 * (m + v) + 7 = p * q)
    (hmodp : L ≤ v % p) (hmodq : L ≤ v % q) :
    (∀ i, i ≤ L → a (m + i) = v - i) ∧
    (∀ n, m ≤ n → n ≤ m + L → 0 < a n) := by
  have hlin : ∀ i, i ≤ L → a (m + i) = v - i := by
    intro i hi
    induction i with
    | zero => simpa using hav
    | succ i ih =>
      have hai : a (m + i) = v - i := ih (by omega)
      have hpos : 0 < a (m + i) := by omega
      have hcand : 8 * ((m + i) + a (m + i)) + 7 = p * q := by omega
      have hndp : ¬ p ∣ a (m + i) := by
        intro hdvd
        have hmod0 : (v - i) % p = 0 := by rw [← hai]; exact Nat.mod_eq_zero_of_dvd hdvd
        have hvp : v = p * (v / p) + v % p := (Nat.div_add_mod v p).symm
        have hsub : v - i = p * (v / p) + (v % p - i) := by omega
        have hlt : v % p - i < p := by
          have := Nat.mod_lt v hp.pos
          omega
        have hpos_r : 0 < v % p - i := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod0
        omega
      have hndq : ¬ q ∣ a (m + i) := by
        intro hdvd
        have hmod0 : (v - i) % q = 0 := by rw [← hai]; exact Nat.mod_eq_zero_of_dvd hdvd
        have hvq : v = q * (v / q) + v % q := (Nat.div_add_mod v q).symm
        have hsub : v - i = q * (v / q) + (v % q - i) := by omega
        have hlt : v % q - i < q := by
          have := Nat.mod_lt v hq.pos
          omega
        have hpos_r : 0 < v % q - i := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod0
        omega
      have hcp : Nat.Coprime (a (m + i)) p := (hp.coprime_iff_not_dvd.mpr hndp).symm
      have hcq : Nat.Coprime (a (m + i)) q := (hq.coprime_iff_not_dvd.mpr hndq).symm
      have hgcd : Nat.gcd (a (m + i)) (8 * (m + i) + 7) = 1 := by
        rw [gcd_eq_gcd_cand (m + i), hcand]
        exact hcp.mul_right hcq
      have hstep := a_step_pos (by omega : 1 ≤ m + i) hpos
      rw [hgcd, hai] at hstep
      omega
  refine ⟨hlin, ?_⟩
  intro n h1 h2
  have := hlin (n - m) (by omega)
  have hEq : m + (n - m) = n := by omega
  rw [hEq] at this
  omega

private lemma a_20_zero : a 20 = 0 := by decide

private lemma a_188_zero : a 188 = 0 := by
  have ha21 : a 21 = 167 := a_step_zero (by omega) a_20_zero
  exact (prime_unit_run (m := 21) (v := 167) (N := 188) (by omega) ha21 (by omega)
    (by omega) (by norm_num)).2.1

private lemma interval_188_1682 :
    a 1682 = 0 ∧ (∀ n, 188 < n → n < 1682 → 0 < a n) ∧
    Nat.gcd (a (1682 - 1)) (8 * (1682 - 1) + 7) = 1 := by
  have h189 : a 189 = 1511 := a_step_zero (by omega) a_188_zero
  have h190 : a 190 = 1510 := step_pos_val 1 (by omega) h189 (by omega) (by norm_num)
  have h191 : a 191 = 1509 := step_pos_val 1 (by omega) h190 (by omega) (by norm_num)
  have h192 : a 192 = 1508 := step_pos_val 1 (by omega) h191 (by omega) (by norm_num)
  have h193 : a 193 = 1507 := step_pos_val 1 (by omega) h192 (by omega) (by norm_num)
  have h194 : a 194 = 1496 := step_pos_val 11 (by omega) h193 (by omega) (by norm_num)
  have h195 : a 195 = 1495 := step_pos_val 1 (by omega) h194 (by omega) (by norm_num)
  have h196 : a 196 = 1494 := step_pos_val 1 (by omega) h195 (by omega) (by norm_num)
  have h197 : a 197 = 1485 := step_pos_val 9 (by omega) h196 (by omega) (by norm_num)
  obtain ⟨_, hz, hpos, hlast⟩ := prime_unit_run (m := 197) (v := 1485) (N := 1682)
    (by omega) h197 (by omega) (by omega) (by norm_num)
  refine ⟨hz, ?_, hlast⟩
  intro n h1 h2
  by_cases h197le : 197 ≤ n
  · exact hpos n h197le h2
  · interval_cases n <;> omega

private lemma interval_1682_15020 :
    a 15020 = 0 ∧ (∀ n, 1682 < n → n < 15020 → 0 < a n) ∧
    Nat.gcd (a (15020 - 1)) (8 * (15020 - 1) + 7) = 1 := by
  have h1683 : a 1683 = 13463 := a_step_zero (by omega) interval_188_1682.1
  have h1684 : a 1684 = 13462 := step_pos_val 1 (by omega) h1683 (by omega) (by norm_num)
  have h1685 : a 1685 = 13461 := step_pos_val 1 (by omega) h1684 (by omega) (by norm_num)
  have h1686 : a 1686 = 13460 := step_pos_val 1 (by omega) h1685 (by omega) (by norm_num)
  have h1687 : a 1687 = 13455 := step_pos_val 5 (by omega) h1686 (by omega) (by norm_num)
  have h1688 : a 1688 = 13452 := step_pos_val 3 (by omega) h1687 (by omega) (by norm_num)
  have h1689 : a 1689 = 13393 := step_pos_val 59 (by omega) h1688 (by omega) (by norm_num)
  have h1690 : a 1690 = 13392 := step_pos_val 1 (by omega) h1689 (by omega) (by norm_num)
  have h1691 : a 1691 = 13365 := step_pos_val 27 (by omega) h1690 (by omega) (by norm_num)
  have h1692 : a 1692 = 13360 := step_pos_val 5 (by omega) h1691 (by omega) (by norm_num)
  have h1693 : a 1693 = 13359 := step_pos_val 1 (by omega) h1692 (by omega) (by norm_num)
  have h1694 : a 1694 = 13356 := step_pos_val 3 (by omega) h1693 (by omega) (by norm_num)
  have h1695 : a 1695 = 13349 := step_pos_val 7 (by omega) h1694 (by omega) (by norm_num)
  have h1696 : a 1696 = 13348 := step_pos_val 1 (by omega) h1695 (by omega) (by norm_num)
  have h1697 : a 1697 = 13347 := step_pos_val 1 (by omega) h1696 (by omega) (by norm_num)
  have h1698 : a 1698 = 13346 := step_pos_val 1 (by omega) h1697 (by omega) (by norm_num)
  have h1699 : a 1699 = 13345 := step_pos_val 1 (by omega) h1698 (by omega) (by norm_num)
  have h1700 : a 1700 = 13344 := step_pos_val 1 (by omega) h1699 (by omega) (by norm_num)
  have h1701 : a 1701 = 13343 := step_pos_val 1 (by omega) h1700 (by omega) (by norm_num)
  have h1702 : a 1702 = 13342 := step_pos_val 1 (by omega) h1701 (by omega) (by norm_num)
  have h1703 : a 1703 = 13341 := step_pos_val 1 (by omega) h1702 (by omega) (by norm_num)
  have h1704 : a 1704 = 13340 := step_pos_val 1 (by omega) h1703 (by omega) (by norm_num)
  have h1705 : a 1705 = 13317 := step_pos_val 23 (by omega) h1704 (by omega) (by norm_num)
  have h1706 : a 1706 = 13314 := step_pos_val 3 (by omega) h1705 (by omega) (by norm_num)
  obtain ⟨_, hz, hpos, hlast⟩ := prime_unit_run (m := 1706) (v := 13314) (N := 15020)
    (by omega) h1706 (by omega) (by omega) (by norm_num)
  refine ⟨hz, ?_, hlast⟩
  intro n h1 h2
  by_cases h1706le : 1706 ≤ n
  · exact hpos n h1706le h2
  · interval_cases n <;> omega

private lemma interval_15020_134504 :
    a 134504 = 0 ∧ (∀ n, 15020 < n → n < 134504 → 0 < a n) ∧
    Nat.gcd (a (134504 - 1)) (8 * (134504 - 1) + 7) = 1 := by
  have h15021 : a 15021 = 120167 := a_step_zero (by omega) interval_1682_15020.1
  obtain ⟨hlin, hpos1⟩ := semiprime_unit_run (m := 15021) (v := 120167) (L := 373) (p := 673) (q := 1607)
    (by omega) h15021 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15394 : a 15394 = 119794 := by
    have h := hlin 373 (le_refl 373)
    have h1 : 15021 + 373 = 15394 := by norm_num
    have h2 : 120167 - 373 = 119794 := by norm_num
    rw [h1, h2] at h
    exact h
  have h15395 : a 15395 = 119121 := by
    rw [step_pos_val 673 (by omega) h15394 (by omega) (by norm_num)]
  have h15396 : a 15396 = 119120 := by
    rw [step_pos_val 1 (by omega) h15395 (by omega) (by norm_num)]
  have h15397 : a 15397 = 119115 := by
    rw [step_pos_val 5 (by omega) h15396 (by omega) (by norm_num)]
  have h15398 : a 15398 = 119106 := by
    rw [step_pos_val 9 (by omega) h15397 (by omega) (by norm_num)]
  obtain ⟨_, hz, hpos2, hlast⟩ := prime_unit_run (m := 15398) (v := 119106) (N := 134504)
    (by omega) h15398 (by omega) (by omega) (by norm_num)
  refine ⟨hz, ?_, hlast⟩
  intro n h1 h2
  by_cases h15394le : n ≤ 15394
  · exact hpos1 n (by omega) h15394le
  · by_cases h15398le : 15398 ≤ n
    · exact hpos2 n h15398le h2
    · interval_cases n <;> omega

private lemma interval_134504_1210544 :
    a 1210544 = 0 ∧ (∀ n, 134504 < n → n < 1210544 → 0 < a n) ∧
    Nat.gcd (a (1210544 - 1)) (8 * (1210544 - 1) + 7) = 1 := by
  have h134505 : a 134505 = 1076039 := a_step_zero (by omega) interval_15020_134504.1
  obtain ⟨_, hz, hpos, hlast⟩ := prime_unit_run (m := 134505) (v := 1076039) (N := 1210544)
    (by omega) h134505 (by omega) (by omega) (by norm_num)
  exact ⟨hz, fun n h1 h2 => hpos n (by omega) h2, hlast⟩

private lemma reset_ge_1210544 {r k : ℕ} (hr : 188 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7)) (hz : a (k + 1) = 0) :
    1210544 ≤ r := by
  by_contra hlt
  have hcheck : ∀ r₀ r₁ : ℕ, r₀ < r₁ → a r₁ = 0 → (∀ n, r₀ < n → n < r₁ → 0 < a n) →
      Nat.gcd (a (r₁ - 1)) (8 * (r₁ - 1) + 7) = 1 → r = r₀ → False := by
    intro r₀ r₁ hr01 hz₁ hpos₁ hlast hr_eq
    subst hr_eq
    have hk1_ge : r₁ ≤ k + 1 := by
      by_contra hlt1
      have := hpos₁ (k + 1) (by omega) (by omega)
      omega
    have hk1_le : k + 1 ≤ r₁ := by
      by_contra hgt1
      have := hpos r₁ hr01 (by omega)
      omega
    have hk_eq : k = r₁ - 1 := by omega
    rw [hk_eq, hlast] at hgk
    omega
  by_cases h1 : r = 188
  · exact hcheck 188 1682 (by omega) interval_188_1682.1 interval_188_1682.2.1 interval_188_1682.2.2 h1
  · by_cases h2 : r < 1682
    · have := interval_188_1682.2.1 r (by omega) h2
      omega
    · by_cases h3 : r = 1682
      · exact hcheck 1682 15020 (by omega) interval_1682_15020.1 interval_1682_15020.2.1 interval_1682_15020.2.2 h3
      · by_cases h4 : r < 15020
        · have := interval_1682_15020.2.1 r (by omega) h4
          omega
        · by_cases h5 : r = 15020
          · exact hcheck 15020 134504 (by omega) interval_15020_134504.1 interval_15020_134504.2.1 interval_15020_134504.2.2 h5
          · by_cases h6 : r < 134504
            · have := interval_15020_134504.2.1 r (by omega) h6
              omega
            · by_cases h7 : r = 134504
              · exact hcheck 134504 1210544 (by omega) interval_134504_1210544.1 interval_134504_1210544.2.1 interval_134504_1210544.2.2 h7
              · have := interval_134504_1210544.2.1 r (by omega) (by omega)
                omega

private lemma direct_zero_arithmetic {r k : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7)) (hz : a (k + 1) = 0) :
    a k = Nat.gcd (a k) (8 * k + 7) ∧
    a k ∣ 8 * k + 7 ∧
    a k % 2 = 1 ∧
    3 ≤ a k ∧
    Nat.gcd (a k) (8 * (k + 1) + 7) = 1 ∧
    3 * a k ≤ 8 * k + 7 := by
  have hak_pos : 0 < a k := hpos k hrk (le_refl k)
  have hstep := a_step_pos (by omega : 1 ≤ k) hak_pos
  have hle : Nat.gcd (a k) (8 * k + 7) ≤ a k := Nat.gcd_le_left _ hak_pos
  have hak_eq : a k = Nat.gcd (a k) (8 * k + 7) := by omega
  have hdvd : a k ∣ 8 * k + 7 := by rw [hak_eq]; exact Nat.gcd_dvd_right _ _
  have hodd : a k % 2 = 1 := by rw [hak_eq]; exact gcd_odd k
  have hge3 : 3 ≤ a k := by omega
  have hcop : Nat.gcd (a k) (8 * (k + 1) + 7) = 1 := by
    rcases hdvd with ⟨q, hq⟩
    have heq : 8 * (k + 1) + 7 = 8 + a k * q := by omega
    rw [heq, Nat.gcd_add_mul_left_right]
    have hcop2 : Nat.Coprime (a k) 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hcop8 : Nat.Coprime (a k) (2 ^ 3) := hcop2.pow_right 3
    simpa using hcop8
  have hak_lt : a k < 8 * k + 7 := by
    have hle_r := a_le_reset hr har hrk (fun j h1 h2 => hpos j h1 (by omega))
    omega
  have h3ak : 3 * a k ≤ 8 * k + 7 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_ge2 : 2 ≤ q := by
      by_contra hlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hq_odd : q % 2 = 1 := by
      have hmod : (8 * k + 7) % 2 = (a k * q) % 2 := congrArg (· % 2) hq
      rw [Nat.mul_mod, hodd] at hmod
      omega
    have hq_ge3 : 3 ≤ q := by omega
    nlinarith
  exact ⟨hak_eq, hdvd, hodd, hge3, hcop, h3ak⟩

private lemma jump_count_split {r m k : ℕ} (hrm : r < m) (hmk : m ≤ k)
    (hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7)) :
    (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r (k + 1))).card =
      (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r m)).card + 1 := by
  have hset : Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r (k + 1)) =
      insert k (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hg⟩
      by_cases hjk : j = k
      · exact Or.inl hjk
      · right
        refine ⟨⟨h1, ?_⟩, hg⟩
        by_contra hge
        have := hunit j (by omega) (by omega)
        omega
    · rintro (rfl | ⟨⟨h1, h2⟩, hg⟩)
      · exact ⟨⟨by omega, by omega⟩, hgk⟩
      · exact ⟨⟨h1, by omega⟩, hg⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]
  intro h _
  omega

private lemma jump_count_growth {r : ℕ} (hr : 1 ≤ r) (har : a r = 0) :
    let Q := Nat.sqrt (9 * (8 * r + 7) + 8)
    ∀ n : ℕ, r < n →
      (∀ j, r < j → j < n → 0 < a j) →
      (n = r + 1 ∨ 1 < Nat.gcd (a (n - 1)) (8 * (n - 1) + 7)) →
      let J := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r n)).card
      (8 * n + 7) + 2 * 2 ^ J + 18 * Q ≤ a n + 18 * 2 ^ J * Q + 10 ∧
      (8 * r + 7) + 2 * 2 ^ J + (8 * J + 18) * Q ≤ a n + 18 * 2 ^ J * Q + 2 := by
  intro Q n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hrn hpos hpost
    dsimp only
    have har1 : a (r + 1) = 8 * r + 7 := a_step_zero hr har
    rcases hpost with rfl | hgn
    · have hJ0 : (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r (r + 1))).card = 0 := by
        have : Finset.Ioo r (r + 1) = ∅ := by ext j; simp
        rw [this]; simp
      rw [hJ0, har1]
      omega
    · set k := n - 1
      have hn_eq : n = k + 1 := by omega
      by_cases hkr : k = r
      · have hnr : n = r + 1 := by omega
        subst hnr
        have hJ0 : (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r (r + 1))).card = 0 := by
          have : Finset.Ioo r (r + 1) = ∅ := by ext j; simp
          rw [this]; simp
        rw [hJ0, har1]
        omega
      · have hrk : r < k := by omega
        have hS_ne : (Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
            (Finset.Icc (r + 1) k)).Nonempty :=
          ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, by omega, Or.inl rfl⟩⟩
        set S := Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
            (Finset.Icc (r + 1) k)
        set m := S.max' hS_ne
        have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
        have hm_icc : r + 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
        have hm_post : m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7) :=
          (Finset.mem_filter.mp hm_mem).2.2
        obtain ⟨hih1, hih2⟩ := ih m (by omega) (by omega)
          (fun j h1 h2 => hpos j h1 (by omega)) hm_post
        have hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1 := by
          intro j h1 h2
          have hpos_g := gcd_pos j
          by_contra hne1
          have hgt1 : 1 < Nat.gcd (a j) (8 * j + 7) := by omega
          have hj1_mem : j + 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, Or.inr ?_⟩
            simpa using hgt1
          have hj1_le : j + 1 ≤ m := Finset.le_max' S (j + 1) hj1_mem
          omega
        obtain ⟨ha_k, hc_k⟩ := unit_run_eq (by omega : 1 ≤ m) hm_icc.2
          (fun j h1 h2 => hpos j (by omega) (by omega)) hunit
        set g := Nat.gcd (a k) (8 * k + 7)
        have hg_gt1 : 1 < g := hgn
        have hak_pos : 0 < a k := hpos k hrk (by omega)
        have hg_le_ak : g ≤ a k := Nat.gcd_le_left _ hak_pos
        have hDm_le : 8 * (m + a m) + 7 ≤ 9 * (8 * r + 7) + 8 :=
          cand_le_initial hr har (by omega) (fun j h1 h2 => hpos j h1 (by omega))
        have hg_dvd_Dm : g ∣ 8 * (m + a m) + 7 := by
          rw [← hc_k]
          have : g = Nat.gcd (a k) (8 * (k + a k) + 7) := gcd_eq_gcd_cand k
          rw [this]
          exact Nat.gcd_dvd_right _ _
        have hDm_not_prime : ¬ (8 * (m + a m) + 7).Prime := by
          intro hp
          rcases hp.eq_one_or_self_of_dvd g hg_dvd_Dm with h1 | hself
          · omega
          · omega
        have hmf_le_Q : (8 * (m + a m) + 7).minFac ≤ Q := by
          rw [Nat.le_sqrt]
          have hsq := Nat.minFac_sq_le_self (by omega) hDm_not_prime
          have hsq' : (8 * (m + a m) + 7).minFac * (8 * (m + a m) + 7).minFac ≤ 8 * (m + a m) + 7 := by
            simpa [sq] using hsq
          exact le_trans hsq' hDm_le
        have hmf_gt1 : 1 < (8 * (m + a m) + 7).minFac :=
          (Nat.minFac_prime (by omega)).one_lt
        have hu_le : k - m ≤ Q - 1 := by
          have := unit_run_le_minFac (by omega : 1 ≤ m) hm_icc.2
            (fun j h1 h2 => hpos j (by omega) (by omega)) hunit hmf_gt1
          omega
        have hak_le_r : a k ≤ 8 * r + 7 :=
          a_le_reset hr har hrk (fun j h1 h2 => hpos j h1 (by omega))
        have hak_lt_8k7 : a k < 8 * k + 7 := by omega
        have hg_dvd_I : g ∣ (8 * k + 7) - a k := by
          have h1 : g ∣ a k := Nat.gcd_dvd_left _ _
          have h2 : g ∣ 8 * k + 7 := Nat.gcd_dvd_right _ _
          exact Nat.dvd_sub h2 h1
        have hg_le_I : g ≤ (8 * k + 7) - a k := Nat.le_of_dvd (by omega) hg_dvd_I
        have hstep : a n = a k - g := by
          rw [hn_eq]
          exact a_step_pos (by omega) hak_pos
        have hJ_eq : (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r n)).card =
            (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r m)).card + 1 := by
          rw [hn_eq]
          exact jump_count_split (by omega) hm_icc.2 hunit hg_gt1
        set Jm := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r m)).card
        rw [hJ_eq]
        have hpow : 2 ^ (Jm + 1) = 2 * 2 ^ Jm := by ring
        have hQ_ge1 : 1 ≤ Q := by
          rw [Nat.le_sqrt]
          omega
        rw [hpow]
        have hmul1 : 18 * (2 * 2 ^ Jm) * Q = 2 * (18 * 2 ^ Jm * Q) := by ring
        have hmul2 : (8 * (Jm + 1) + 18) * Q = (8 * Jm + 18) * Q + 8 * Q := by ring
        rw [hmul1, hmul2]
        have ham_le_r : a m ≤ 8 * r + 7 :=
          a_le_reset hr har (by omega) (fun j h1 h2 => hpos j h1 (by omega))
        have ham_lt_8m7 : a m < 8 * m + 7 := by omega
        omega

private lemma direct_zero_jump_bound {r k : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7)) (hz : a (k + 1) = 0) :
    let J := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioc r k)).card
    let Q := Nat.sqrt (9 * (8 * r + 7) + 8)
    2 * (8 * r + 7) + 3 * 2 ^ J + (16 * J + 27) * Q ≤ 27 * 2 ^ J * Q + 3 := by
  intro J Q
  have hS_ne : (Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
      (Finset.Icc (r + 1) k)).Nonempty :=
    ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, by omega, Or.inl rfl⟩⟩
  set S := Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
      (Finset.Icc (r + 1) k)
  set m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_icc : r + 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
  have hm_post : m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7) :=
    (Finset.mem_filter.mp hm_mem).2.2
  obtain ⟨hih1, hih2⟩ := jump_count_growth hr har m (by omega)
    (fun j h1 h2 => hpos j h1 (by omega)) hm_post
  have hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1 := by
    intro j h1 h2
    have hpos_g := gcd_pos j
    by_contra hne1
    have hgt1 : 1 < Nat.gcd (a j) (8 * j + 7) := by omega
    have hj1_mem : j + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, Or.inr ?_⟩
      simpa using hgt1
    have hj1_le : j + 1 ≤ m := Finset.le_max' S (j + 1) hj1_mem
    omega
  obtain ⟨ha_k, hc_k⟩ := unit_run_eq (by omega : 1 ≤ m) hm_icc.2
    (fun j h1 h2 => hpos j (by omega) (by omega)) hunit
  have hDm_le : 8 * (m + a m) + 7 ≤ 9 * (8 * r + 7) + 8 :=
    cand_le_initial hr har (by omega) (fun j h1 h2 => hpos j h1 (by omega))
  set g := Nat.gcd (a k) (8 * k + 7)
  have hak_pos : 0 < a k := hpos k hrk (le_refl k)
  have hg_le_ak : g ≤ a k := Nat.gcd_le_left _ hak_pos
  have hg_dvd_Dm : g ∣ 8 * (m + a m) + 7 := by
    rw [← hc_k]
    have : g = Nat.gcd (a k) (8 * (k + a k) + 7) := gcd_eq_gcd_cand k
    rw [this]
    exact Nat.gcd_dvd_right _ _
  have hDm_not_prime : ¬ (8 * (m + a m) + 7).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd g hg_dvd_Dm with h1 | hself
    · omega
    · omega
  have hmf_le_Q : (8 * (m + a m) + 7).minFac ≤ Q := by
    rw [Nat.le_sqrt]
    have hsq := Nat.minFac_sq_le_self (by omega) hDm_not_prime
    have hsq' : (8 * (m + a m) + 7).minFac * (8 * (m + a m) + 7).minFac ≤ 8 * (m + a m) + 7 := by
      simpa [sq] using hsq
    exact le_trans hsq' hDm_le
  have hmf_gt1 : 1 < (8 * (m + a m) + 7).minFac :=
    (Nat.minFac_prime (by omega)).one_lt
  have hu_le : k - m ≤ Q - 1 := by
    have := unit_run_le_minFac (by omega : 1 ≤ m) hm_icc.2
      (fun j h1 h2 => hpos j (by omega) (by omega)) hunit hmf_gt1
    omega
  obtain ⟨_, _, _, _, _, h3ak⟩ := direct_zero_arithmetic hr har hrk hpos hgk hz
  have hIoo_eq : Finset.Ioc r k = Finset.Ioo r (k + 1) := by ext j; simp
  set Jm := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioo r m)).card
  have hJ_eq : J = Jm + 1 := by
    dsimp only [J]
    rw [hIoo_eq]
    exact jump_count_split (by omega) hm_icc.2 hunit hgk
  change (8 * m + 7) + 2 * 2 ^ Jm + 18 * Q ≤ a m + 18 * 2 ^ Jm * Q + 10 at hih1
  change (8 * r + 7) + 2 * 2 ^ Jm + (8 * Jm + 18) * Q ≤ a m + 18 * 2 ^ Jm * Q + 2 at hih2
  rw [hJ_eq]
  have hpow : 2 ^ (Jm + 1) = 2 * 2 ^ Jm := by ring
  have hQ_ge1 : 1 ≤ Q := by
    rw [Nat.le_sqrt]
    omega
  rw [hpow]
  have hmul1 : 27 * (2 * 2 ^ Jm) * Q = 3 * (18 * 2 ^ Jm * Q) := by ring
  have hmul2 : (16 * (Jm + 1) + 27) * Q = 2 * ((8 * Jm + 18) * Q) + 7 * Q := by ring
  rw [hmul1, hmul2]
  have ham_le_r : a m ≤ 8 * r + 7 :=
    a_le_reset hr har (by omega) (fun j h1 h2 => hpos j h1 (by omega))
  have ham_lt_8m7 : a m < 8 * m + 7 := by omega
  omega

private lemma jump_count_ge_seven {r J : ℕ} (hr : 1210544 ≤ r)
    (hbound : 2 * (8 * r + 7) + 3 * 2 ^ J + (16 * J + 27) * Nat.sqrt (9 * (8 * r + 7) + 8) ≤
      27 * 2 ^ J * Nat.sqrt (9 * (8 * r + 7) + 8) + 3) :
    7 ≤ J := by
  set P := 8 * r + 7
  set Q := Nat.sqrt (9 * P + 8)
  have hP : 9684359 ≤ P := by omega
  have hQ2 : Q * Q ≤ 9 * P + 8 := Nat.sqrt_le (9 * P + 8)
  by_contra hlt
  have hJ6 : J ≤ 6 := by omega
  interval_cases J
  all_goals nlinarith

/-- Small-final-jump direct zero landings (`a k ≤ Nat.sqrt (8 * (k + a k) + 7)`) in a reset
interval starting at `r ≥ 1210544`, carrying all proved arithmetic, divisibility, coprimality,
and exponential jump-count obstructions. -/
def H1 : Prop :=
  ∀ r k : ℕ, 1210544 ≤ r → a r = 0 → r < k →
    (∀ j, r < j → j ≤ k → 0 < a j) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    a (k + 1) = 0 →
    a k = Nat.gcd (a k) (8 * k + 7) →
    a k ∣ 8 * k + 7 →
    a k % 2 = 1 →
    3 ≤ a k →
    Nat.gcd (a k) (8 * (k + 1) + 7) = 1 →
    3 * a k ≤ 8 * k + 7 →
    11 * k ≤ 59 * r + 49 →
    let J := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioc r k)).card
    let Q := Nat.sqrt (9 * (8 * r + 7) + 8)
    7 ≤ J →
    2 * (8 * r + 7) + 3 * 2 ^ J + (16 * J + 27) * Q ≤ 27 * 2 ^ J * Q + 3 →
    a k ≤ Nat.sqrt (8 * (k + a k) + 7) →
    (8 * (k + 1) + 7).Prime

/-- Large-final-jump direct zero landings (`Nat.sqrt (8 * (k + a k) + 7) < a k`) in a reset
interval starting at `r ≥ 1210544`, carrying all proved arithmetic, divisibility, coprimality,
exponential jump-count, and small-cofactor obstructions. -/
def H2 : Prop :=
  ∀ r k : ℕ, 1210544 ≤ r → a r = 0 → r < k →
    (∀ j, r < j → j ≤ k → 0 < a j) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    a (k + 1) = 0 →
    a k = Nat.gcd (a k) (8 * k + 7) →
    a k ∣ 8 * k + 7 →
    a k % 2 = 1 →
    3 ≤ a k →
    Nat.gcd (a k) (8 * (k + 1) + 7) = 1 →
    3 * a k ≤ 8 * k + 7 →
    11 * k ≤ 59 * r + 49 →
    let J := (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioc r k)).card
    let Q := Nat.sqrt (9 * (8 * r + 7) + 8)
    7 ≤ J →
    2 * (8 * r + 7) + 3 * 2 ^ J + (16 * J + 27) * Q ≤ 27 * 2 ^ J * Q + 3 →
    Nat.sqrt (8 * (k + a k) + 7) < a k →
    (8 * k + 7) / a k + 8 ≤ Nat.sqrt (8 * (k + a k) + 7) →
    (8 * (k + 1) + 7).Prime

theorem main : H1 → H2 → OMA.R_oeis_a261308_R2.H1 := by
  intro h1 h2 r k hr har hrk hpos _ hgk hz hlin
  have hr_big : 1210544 ≤ r := reset_ge_1210544 hr har hrk hpos hgk hz
  have hk_lin : 11 * k ≤ 59 * r + 49 := by omega
  obtain ⟨hak_eq, hdvd, hodd, hge3, hcop, h3ak⟩ :=
    direct_zero_arithmetic (by omega) har hrk hpos hgk hz
  have hjump := direct_zero_jump_bound (by omega) har hrk hpos hgk hz
  have hJ7 : 7 ≤ (Finset.filter (fun j => 1 < Nat.gcd (a j) (8 * j + 7)) (Finset.Ioc r k)).card :=
    jump_count_ge_seven hr_big hjump
  by_cases hsmall : a k ≤ Nat.sqrt (8 * (k + a k) + 7)
  · exact h1 r k hr_big har hrk hpos hgk hz hak_eq hdvd hodd hge3 hcop h3ak hk_lin hJ7 hjump hsmall
  · have hlarge : Nat.sqrt (8 * (k + a k) + 7) < a k := by omega
    have hcof : (8 * k + 7) / a k + 8 ≤ Nat.sqrt (8 * (k + a k) + 7) := by
      set D := 8 * (k + a k) + 7
      set q := (8 * k + 7) / a k
      have hq_mul : q * a k = 8 * k + 7 := Nat.div_mul_cancel hdvd
      have hD_eq : (q + 8) * a k = D := by
        calc (q + 8) * a k = q * a k + 8 * a k := by ring
        _ = (8 * k + 7) + 8 * a k := by rw [hq_mul]
        _ = D := by omega
      have hD_lt : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
      have hle_prod : (Nat.sqrt D + 1) * (Nat.sqrt D + 1) ≤ (Nat.sqrt D + 1) * a k :=
        Nat.mul_le_mul_left (Nat.sqrt D + 1) (by omega)
      have hlt_prod : (q + 8) * a k < (Nat.sqrt D + 1) * a k := by omega
      have hlt_q : q + 8 < Nat.sqrt D + 1 := Nat.lt_of_mul_lt_mul_right hlt_prod
      omega
    exact h2 r k hr_big har hrk hpos hgk hz hak_eq hdvd hodd hge3 hcop h3ak hk_lin hJ7 hjump hlarge hcof

end OMA.R_oeis_a261308_R2_H1_R1
