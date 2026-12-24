import OMAReductions.R_oeis_a261308_R1
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Reduction oeis-a261308.R1.H2.R2 of oeis-a261308.R1.H2.
-- Credit: @science-prince
-- Proves unconditionally for every countdown interval starting from a reset r ≥ 333 (which covers
-- all zeros n > 3000):
--   1. Reset safety: D(r+1) = 9P+8 is prime or has minFac ≤ a(r+1) = P, where P = 8r+7.
--   2. Unit-step preservation: gcd(a(k), 8k+7) = 1 preserves the safety invariant.
--   3. First nonunit decrement safety: the first gcd > 1 step after a reset preserves safety.
--   4. Telescoping linear bound: every post-jump state satisfies 16(P - a) ≤ 5(9P + 8 - D).
--   5. Deep-drop threshold: every post-jump state with D ≥ 6P automatically preserves safety.
-- Reduces oeis-a261308.R1.H2 to two hypotheses for second-or-later nonunit decrements with D < 6P:
--   H1: direct-zero landing (a(k+1) = 0) yields a prime output 8(k+1)+7;
--   H2: non-terminating jumps (a(k+1) > 0) preserve the least-prime-factor safety invariant.

namespace OMA.R_oeis_a261308_R1_H2_R2

open OMA.S_oeis_a261308

lemma a_two : a 2 = 0 := by
  decide

lemma a_succ_eq (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (8 * n + 7) : ℤ)) := by
  have h0 : n ≠ 0 := by omega
  simp [a, h0]

lemma a_succ_of_zero (n : ℕ) (hn : 1 ≤ n) (hz : a n = 0) :
    a (n + 1) = 8 * n + 7 := by
  rw [a_succ_eq n hn, hz, Nat.gcd_zero_left]
  omega

lemma a_succ_of_pos (n : ℕ) (hn : 1 ≤ n) (hpos : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (8 * n + 7) := by
  rw [a_succ_eq n hn]
  have hle : Nat.gcd (a n) (8 * n + 7) ≤ a n := Nat.gcd_le_left _ hpos
  omega

lemma gcd_pos_of_pos (k : ℕ) (hpos : 0 < a k) :
    1 ≤ Nat.gcd (a k) (8 * k + 7) := by
  exact Nat.pos_of_ne_zero (by
    intro h
    have := (Nat.gcd_eq_zero_iff.mp h).1
    omega)

lemma gcd_eq_gcd_cand (k : ℕ) :
    Nat.gcd (a k) (8 * (k + a k) + 7) = Nat.gcd (a k) (8 * k + 7) := by
  have h : 8 * (k + a k) + 7 = (8 * k + 7) + a k * 8 := by ring
  rw [h, Nat.gcd_add_mul_left_right]

lemma gcd_odd_ge_three (k : ℕ) (hgt : 1 < Nat.gcd (a k) (8 * k + 7)) :
    3 ≤ Nat.gcd (a k) (8 * k + 7) := by
  by_contra hlt
  have heq : Nat.gcd (a k) (8 * k + 7) = 2 := by omega
  have hdvd : 2 ∣ 8 * k + 7 := heq ▸ Nat.gcd_dvd_right (a k) (8 * k + 7)
  omega

lemma cand_step (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < a k) :
    8 * (k + 1 + a (k + 1)) + 7 + 8 * (Nat.gcd (a k) (8 * k + 7) - 1) =
      8 * (k + a k) + 7 := by
  have hsucc := a_succ_of_pos k hk hpos
  have hle : Nat.gcd (a k) (8 * k + 7) ≤ a k := Nat.gcd_le_left _ hpos
  have hge : 1 ≤ Nat.gcd (a k) (8 * k + 7) := gcd_pos_of_pos k hpos
  omega

lemma cand_le_of_pos_interval (r : ℕ) (hr : 1 ≤ r) (hz : a r = 0) :
    ∀ m, r + 1 ≤ m → (∀ j, r < j → j < m → 0 < a j) →
      8 * (m + a m) + 7 ≤ 9 * (8 * r + 7) + 8 := by
  intro m hm hpos
  induction m, hm using Nat.le_induction with
  | base =>
    rw [a_succ_of_zero r hr hz]
    omega
  | succ k hk ih =>
    have hpos_k : 0 < a k := hpos k (by omega) (by omega)
    have hstep := cand_step k (by omega) hpos_k
    have hih := ih (fun j hj1 hj2 => hpos j hj1 (by omega))
    omega

lemma exists_prev_zero (n : ℕ) (hn : 2 < n) :
    ∃ r, 1 ≤ r ∧ r < n ∧ a r = 0 ∧ ∀ k, r < k → k < n → 0 < a k := by
  let P : ℕ → Prop := fun m => 1 ≤ m ∧ a m = 0
  let r := Nat.findGreatest P (n - 1)
  have h2 : 2 ≤ n - 1 := by omega
  have h2p : P 2 := ⟨by omega, a_two⟩
  have hr_spec : P r := Nat.findGreatest_spec (P := P) (m := 2) h2 h2p
  have hr_le : r ≤ n - 1 := Nat.findGreatest_le (n - 1)
  refine ⟨r, hr_spec.1, by omega, hr_spec.2, ?_⟩
  intro k hk1 hk2
  by_contra h0
  have hak : a k = 0 := by omega
  have hkle : k ≤ r := Nat.le_findGreatest (P := P) (by omega) ⟨by omega, hak⟩
  omega

lemma countdown_le_reset (r : ℕ) (hr : 1 ≤ r) (hz : a r = 0) :
    ∀ j, (∀ i, i < j → 0 < a (r + 1 + i)) → a (r + 1 + j) + j ≤ 8 * r + 7 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [a_succ_of_zero r hr hz]
  | succ j ih =>
    intro hpos
    have hj : 0 < a (r + 1 + j) := hpos j (by omega)
    have hih : a (r + 1 + j) + j ≤ 8 * r + 7 := ih (fun i hi => hpos i (by omega))
    have hsucc : a (r + 1 + j + 1) = a (r + 1 + j) - Nat.gcd (a (r + 1 + j)) (8 * (r + 1 + j) + 7) :=
      a_succ_of_pos (r + 1 + j) (by omega) hj
    have hgcd : 1 ≤ Nat.gcd (a (r + 1 + j)) (8 * (r + 1 + j) + 7) := gcd_pos_of_pos _ hj
    have hle : Nat.gcd (a (r + 1 + j)) (8 * (r + 1 + j) + 7) ≤ a (r + 1 + j) :=
      Nat.gcd_le_left _ hj
    have heq : r + 1 + (j + 1) = r + 1 + j + 1 := by omega
    rw [heq, hsucc]
    omega

lemma reset_ge_333 (n r : ℕ) (hn : 3000 < n) (hr : 1 ≤ r) (hrn : r < n)
    (hz : a r = 0) (hpos : ∀ k, r < k → k < n → 0 < a k) :
    333 ≤ r := by
  have hle := countdown_le_reset r hr hz (n - (r + 1)) (fun i hi => hpos (r + 1 + i) (by omega) (by omega))
  omega

lemma reset_safe (r : ℕ) (hr : 1 ≤ r) (hz : a r = 0) :
    (8 * (r + 1 + a (r + 1)) + 7).Prime ∨
      (8 * (r + 1 + a (r + 1)) + 7).minFac ≤ a (r + 1) := by
  rw [a_succ_of_zero r hr hz]
  by_cases hp : (8 * (r + 1 + (8 * r + 7)) + 7).Prime
  · exact Or.inl hp
  · right
    have hsq : ((8 * (r + 1 + (8 * r + 7)) + 7).minFac) ^ 2 ≤ 8 * (r + 1 + (8 * r + 7)) + 7 :=
      Nat.minFac_sq_le_self (by omega) hp
    nlinarith only [hsq, hr]

lemma unit_step_safe (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < a k)
    (hg : Nat.gcd (a k) (8 * k + 7) = 1)
    (hsafe : (8 * (k + a k) + 7).Prime ∨ (8 * (k + a k) + 7).minFac ≤ a k) :
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1) := by
  have hcand : 8 * (k + 1 + a (k + 1)) + 7 = 8 * (k + a k) + 7 := by
    have := cand_step k hk hpos
    rw [hg] at this
    omega
  have hsucc : a (k + 1) = a k - 1 := by
    rw [a_succ_of_pos k hk hpos, hg]
  rw [hcand, hsucc]
  rcases hsafe with hp | hle
  · exact Or.inl hp
  · right
    by_cases heq : (8 * (k + a k) + 7).minFac = a k
    · exfalso
      have hmin_ge : 2 ≤ (8 * (k + a k) + 7).minFac :=
        Nat.Prime.two_le (Nat.minFac_prime (by omega))
      have hdvd_cand : (8 * (k + a k) + 7).minFac ∣ 8 * (k + a k) + 7 :=
        Nat.minFac_dvd _
      have hdvd_a : (8 * (k + a k) + 7).minFac ∣ a k := by rw [heq]
      have hdvd_gcd : (8 * (k + a k) + 7).minFac ∣ Nat.gcd (a k) (8 * (k + a k) + 7) :=
        Nat.dvd_gcd hdvd_a hdvd_cand
      rw [gcd_eq_gcd_cand, hg] at hdvd_gcd
      have : (8 * (k + a k) + 7).minFac ≤ 1 := Nat.le_of_dvd (by omega) hdvd_gcd
      omega
    · omega

lemma unit_run_values (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∀ e, (∀ i, i < e → 0 < a (k₀ + i) ∧ Nat.gcd (a (k₀ + i)) (8 * (k₀ + i) + 7) = 1) →
      a (k₀ + e) + e = a k₀ ∧ 8 * (k₀ + e + a (k₀ + e)) + 7 = 8 * (k₀ + a k₀) + 7 := by
  intro e
  induction e with
  | zero =>
    intro _
    simp
  | succ e ih =>
    intro h
    have hprev := ih (fun i hi => h i (by omega))
    have hcur := h e (by omega)
    have hsucc : a (k₀ + e + 1) = a (k₀ + e) - 1 := by
      rw [a_succ_of_pos (k₀ + e) (by omega) hcur.1, hcur.2]
    have heq : k₀ + (e + 1) = k₀ + e + 1 := by omega
    rw [heq, hsucc]
    omega

lemma unit_run_lt_gcd (k₀ e : ℕ) (hk₀ : 1 ≤ k₀)
    (hrun : ∀ i, i < e → 0 < a (k₀ + i) ∧ Nat.gcd (a (k₀ + i)) (8 * (k₀ + i) + 7) = 1)
    (hgt : 1 < Nat.gcd (a (k₀ + e)) (8 * (k₀ + e) + 7)) :
    e < Nat.gcd (a (k₀ + e)) (8 * (k₀ + e) + 7) := by
  set g := Nat.gcd (a (k₀ + e)) (8 * (k₀ + e) + 7)
  by_contra hle
  have hge : g ≤ e := by omega
  have hi_lt : e - g < e := by omega
  have hvals_e := unit_run_values k₀ hk₀ e hrun
  have hvals_i := unit_run_values k₀ hk₀ (e - g) (fun i hi => hrun i (by omega))
  have ha_i : a (k₀ + (e - g)) = a (k₀ + e) + g := by omega
  have hdvd_a : g ∣ a (k₀ + (e - g)) := by
    rw [ha_i]
    exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_refl g)
  have hcand_eq : 8 * (k₀ + (e - g) + a (k₀ + (e - g))) + 7 = 8 * (k₀ + e + a (k₀ + e)) + 7 := by
    omega
  have hdvd_cand : g ∣ 8 * (k₀ + (e - g) + a (k₀ + (e - g))) + 7 := by
    rw [hcand_eq]
    have hg_eq : g = Nat.gcd (a (k₀ + e)) (8 * (k₀ + e + a (k₀ + e)) + 7) :=
      (gcd_eq_gcd_cand (k₀ + e)).symm
    rw [hg_eq]
    exact Nat.gcd_dvd_right _ _
  have hdvd_gcd : g ∣ Nat.gcd (a (k₀ + (e - g))) (8 * (k₀ + (e - g) + a (k₀ + (e - g))) + 7) :=
    Nat.dvd_gcd hdvd_a hdvd_cand
  rw [gcd_eq_gcd_cand, (hrun (e - g) hi_lt).2] at hdvd_gcd
  have : g ≤ 1 := Nat.le_of_dvd (by omega) hdvd_gcd
  omega

lemma first_nonunit_safe (r k : ℕ) (hr : 333 ≤ r) (hz : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hunit : ∀ j, r < j → j < k → Nat.gcd (a j) (8 * j + 7) = 1)
    (hgt : 1 < Nat.gcd (a k) (8 * k + 7)) :
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1) := by
  set P := 8 * r + 7
  set d := k - (r + 1)
  set g := Nat.gcd (a k) (8 * k + 7)
  have hk_eq : k = r + 1 + d := by omega
  have hrun : ∀ i, i < d → 0 < a (r + 1 + i) ∧ Nat.gcd (a (r + 1 + i)) (8 * (r + 1 + i) + 7) = 1 :=
    fun i hi => ⟨hpos (r + 1 + i) (by omega) (by omega), hunit (r + 1 + i) (by omega) (by omega)⟩
  have hvals := unit_run_values (r + 1) (by omega) d hrun
  have ha_r1 : a (r + 1) = P := a_succ_of_zero r (by omega) hz
  have ha_k : a k + d = P := by rw [hk_eq]; omega
  have hcand_k : 8 * (k + a k) + 7 = 9 * P + 8 := by rw [hk_eq]; omega
  have hg_dvd_cand : g ∣ 9 * P + 8 := by
    rw [← hcand_k]
    have h1 : g = Nat.gcd (a k) (8 * (k + a k) + 7) := (gcd_eq_gcd_cand k).symm
    rw [h1]
    exact Nat.gcd_dvd_right _ _
  have hg_le_ak : g ≤ a k := Nat.gcd_le_left _ (hpos k hrk (le_refl k))
  have hnot_prime : ¬ (9 * P + 8).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd g hg_dvd_cand with h1 | hself
    · omega
    · omega
  set q := (9 * P + 8).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hq_sq : q ^ 2 ≤ 9 * P + 8 := Nat.minFac_sq_le_self (by omega) hnot_prime
  have hd_lt_q : d < q := by
    by_contra hge
    have hq_le_d : q ≤ d := by omega
    set j₀ := P % q
    have hj₀_lt : j₀ < q := Nat.mod_lt P (by omega)
    have hvals_j₀ := unit_run_values (r + 1) (by omega) j₀ (fun i hi => hrun i (by omega))
    have ha_j₀ : a (r + 1 + j₀) = P - j₀ := by omega
    have hcand_j₀ : 8 * (r + 1 + j₀ + a (r + 1 + j₀)) + 7 = 9 * P + 8 := by omega
    have hq_dvd_a : q ∣ a (r + 1 + j₀) := by
      rw [ha_j₀]
      have hdiv : P = q * (P / q) + P % q := (Nat.div_add_mod P q).symm
      refine ⟨P / q, ?_⟩
      omega
    have hq_dvd_cand : q ∣ 8 * (r + 1 + j₀ + a (r + 1 + j₀)) + 7 := by
      rw [hcand_j₀]
      exact Nat.minFac_dvd _
    have hq_dvd_gcd : q ∣ Nat.gcd (a (r + 1 + j₀)) (8 * (r + 1 + j₀ + a (r + 1 + j₀)) + 7) :=
      Nat.dvd_gcd hq_dvd_a hq_dvd_cand
    rw [gcd_eq_gcd_cand, (hrun j₀ (by omega)).2] at hq_dvd_gcd
    have : q ≤ 1 := Nat.le_of_dvd (by omega) hq_dvd_gcd
    omega
  have hg_dvd_9d8 : g ∣ 9 * d + 8 := by
    have hdecomp : 9 * P + 8 = 9 * a k + (9 * d + 8) := by omega
    rw [hdecomp] at hg_dvd_cand
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 9)).mp hg_dvd_cand
  have hg_le : g ≤ 9 * d + 8 := Nat.le_of_dvd (by omega) hg_dvd_9d8
  by_cases hp' : (8 * (k + 1 + a (k + 1)) + 7).Prime
  · exact Or.inl hp'
  · right
    set q' := (8 * (k + 1 + a (k + 1)) + 7).minFac
    have hq'_sq : q' ^ 2 ≤ 8 * (k + 1 + a (k + 1)) + 7 :=
      Nat.minFac_sq_le_self (by omega) hp'
    have hstep := cand_step k (by omega) (hpos k hrk (le_refl k))
    have hq'_sq_bound : q' ^ 2 ≤ 9 * P + 8 := by omega
    have hP_ge : 2671 ≤ P := by omega
    have h11q : 11 * q ≤ P := by nlinarith only [hq_sq, hP_ge]
    have h11q' : 11 * q' ≤ P := by nlinarith only [hq'_sq_bound, hP_ge]
    have hsucc : a (k + 1) = a k - g := a_succ_of_pos k (by omega) (hpos k hrk (le_refl k))
    have hbound : d + g + q' ≤ P := by omega
    omega

lemma telescoping_bound (r : ℕ) (hr : 1 ≤ r) (hz : a r = 0) :
    ∀ m, r + 1 ≤ m →
      (∀ j, r < j → j < m → 0 < a j) →
      (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)) →
      16 * (8 * r + 7) + 5 * (8 * (m + a m) + 7) ≤
        16 * a m + 5 * (9 * (8 * r + 7) + 8) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hpos hpost
    by_cases hmr : m = r + 1
    · subst hmr
      rw [a_succ_of_zero r hr hz]
      omega
    · have hgt_prev : 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7) := hpost.resolve_left hmr
      set k := m - 1
      have hm_eq : m = k + 1 := by omega
      have hrk : r < k := by omega
      let Q : ℕ → Prop := fun t => t = r + 1 ∨ (r + 1 < t ∧ 1 < Nat.gcd (a (t - 1)) (8 * (t - 1) + 7))
      let k₀ := Nat.findGreatest Q k
      have hr1_le_k : r + 1 ≤ k := by omega
      have hk₀_spec : Q k₀ :=
        Nat.findGreatest_spec (P := Q) (m := r + 1) hr1_le_k (Or.inl rfl)
      have hk₀_le_k : k₀ ≤ k := Nat.findGreatest_le k
      have hk₀_ge : r + 1 ≤ k₀ := by
        rcases hk₀_spec with h | h <;> omega
      have hih : 16 * (8 * r + 7) + 5 * (8 * (k₀ + a k₀) + 7) ≤
          16 * a k₀ + 5 * (9 * (8 * r + 7) + 8) := by
        refine ih k₀ (by omega) hk₀_ge (fun j hj1 hj2 => hpos j hj1 (by omega)) ?_
        rcases hk₀_spec with h | h
        · exact Or.inl h
        · exact Or.inr h.2
      set e := k - k₀
      have hk_eq : k = k₀ + e := by omega
      have hrun : ∀ i, i < e → 0 < a (k₀ + i) ∧ Nat.gcd (a (k₀ + i)) (8 * (k₀ + i) + 7) = 1 := by
        intro i hi
        refine ⟨hpos (k₀ + i) (by omega) (by omega), ?_⟩
        have hge1 : 1 ≤ Nat.gcd (a (k₀ + i)) (8 * (k₀ + i) + 7) :=
          gcd_pos_of_pos _ (hpos (k₀ + i) (by omega) (by omega))
        by_contra hne
        have hgt_i : 1 < Nat.gcd (a (k₀ + i)) (8 * (k₀ + i) + 7) := by omega
        have ht_le : k₀ + i + 1 ≤ k₀ :=
          Nat.le_findGreatest (P := Q) (by omega) (Or.inr ⟨by omega, by simpa using hgt_i⟩)
        omega
      have hvals := unit_run_values k₀ (by omega) e hrun
      have hgt_k : 1 < Nat.gcd (a (k₀ + e)) (8 * (k₀ + e) + 7) := by
        rw [← hk_eq]
        exact hgt_prev
      have he_lt_g : e < Nat.gcd (a k) (8 * k + 7) := by
        rw [hk_eq]
        exact unit_run_lt_gcd k₀ e (by omega) hrun hgt_k
      have hg_ge3 : 3 ≤ Nat.gcd (a k) (8 * k + 7) := gcd_odd_ge_three k hgt_prev
      have hpos_k : 0 < a k := hpos k hrk (by omega)
      have hsucc : a m = a k - Nat.gcd (a k) (8 * k + 7) := by
        rw [hm_eq]
        exact a_succ_of_pos k (by omega) hpos_k
      have hle_g : Nat.gcd (a k) (8 * k + 7) ≤ a k := Nat.gcd_le_left _ hpos_k
      have hstep : 8 * (m + a m) + 7 + 8 * (Nat.gcd (a k) (8 * k + 7) - 1) = 8 * (k + a k) + 7 := by
        rw [hm_eq]
        exact cand_step k (by omega) hpos_k
      rw [← hk_eq] at hvals
      omega

lemma post_jump_safe_of_high_cand (r k : ℕ) (hr : 333 ≤ r) (hz : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgt : 1 < Nat.gcd (a k) (8 * k + 7))
    (hhigh : 6 * (8 * r + 7) ≤ 8 * (k + 1 + a (k + 1)) + 7) :
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1) := by
  by_cases hp : (8 * (k + 1 + a (k + 1)) + 7).Prime
  · exact Or.inl hp
  · right
    by_contra hlt
    set P := 8 * r + 7
    set q := (8 * (k + 1 + a (k + 1)) + 7).minFac
    have hq_sq : q ^ 2 ≤ 8 * (k + 1 + a (k + 1)) + 7 :=
      Nat.minFac_sq_le_self (by omega) hp
    have hcand_le : 8 * (k + 1 + a (k + 1)) + 7 ≤ 9 * P + 8 :=
      cand_le_of_pos_interval r (by omega) hz (k + 1) (by omega) (fun j hj1 hj2 => hpos j hj1 (by omega))
    have htel := telescoping_bound r (by omega) hz (k + 1) (by omega)
      (fun j hj1 hj2 => hpos j hj1 (by omega)) (Or.inr (by simpa using hgt))
    have hP_ge : 2671 ≤ P := by omega
    have h16q : 16 * q + 40 ≤ P := by nlinarith only [hq_sq, hcand_le, hP_ge]
    omega

/-- No second-or-later nonunit decrement in a reset interval with `r ≥ 333` and deep candidate drop
`8 * (k + 1) + 7 < 6 * (8 * r + 7)` lands directly at zero with a composite output. -/
def H1 : Prop :=
  ∀ r k : ℕ, 333 ≤ r → a r = 0 → r < k →
    (∀ j : ℕ, r < j → j ≤ k → 0 < a j) →
    (∃ j : ℕ, r < j ∧ j < k ∧ 1 < Nat.gcd (a j) (8 * j + 7)) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    a (k + 1) = 0 →
    8 * (k + 1) + 7 < 6 * (8 * r + 7) →
    (8 * (k + 1) + 7).Prime

/-- Every non-terminating second-or-later nonunit decrement in a reset interval with `r ≥ 333` and
deep candidate drop `8 * (k + 1 + a (k + 1)) + 7 < 6 * (8 * r + 7)` preserves the least-prime-factor
safety invariant. -/
def H2 : Prop :=
  ∀ r k : ℕ, 333 ≤ r → a r = 0 → r < k →
    (∀ j : ℕ, r < j → j ≤ k → 0 < a j) →
    (∃ j : ℕ, r < j ∧ j < k ∧ 1 < Nat.gcd (a j) (8 * j + 7)) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    0 < a (k + 1) →
    8 * (k + 1 + a (k + 1)) + 7 < 6 * (8 * r + 7) →
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a261308_R1.H2 := by
  intro h1 h2 n hn hzn
  obtain ⟨r, hr1, hrn, hzr, hpos⟩ := exists_prev_zero n (by omega)
  have hr333 : 333 ≤ r := reset_ge_333 n r hn hr1 hrn hzr hpos
  have hsafe_all : ∀ m, r + 1 ≤ m → m ≤ n →
      (8 * (m + a m) + 7).Prime ∨ (8 * (m + a m) + 7).minFac ≤ a m := by
    intro m hm hmn
    induction m, hm using Nat.le_induction with
    | base =>
      exact reset_safe r hr1 hzr
    | succ k hk ih =>
      have hk_lt_n : k < n := by omega
      have hpos_k : 0 < a k := hpos k (by omega) hk_lt_n
      have hgcd_pos : 1 ≤ Nat.gcd (a k) (8 * k + 7) := gcd_pos_of_pos k hpos_k
      by_cases hunit : Nat.gcd (a k) (8 * k + 7) = 1
      · exact unit_step_safe k (by omega) hpos_k hunit (ih (by omega))
      · have hgt : 1 < Nat.gcd (a k) (8 * k + 7) := by omega
        by_cases hfirst : ∀ j, r < j → j < k → Nat.gcd (a j) (8 * j + 7) = 1
        · exact first_nonunit_safe r k hr333 hzr (by omega)
            (fun j hj1 hj2 => hpos j hj1 (by omega)) hfirst hgt
        · push Not at hfirst
          obtain ⟨j, hj1, hj2, hjne⟩ := hfirst
          have hj_gt : 1 < Nat.gcd (a j) (8 * j + 7) := by
            have := gcd_pos_of_pos j (hpos j hj1 (by omega))
            omega
          by_cases hhigh : 6 * (8 * r + 7) ≤ 8 * (k + 1 + a (k + 1)) + 7
          · exact post_jump_safe_of_high_cand r k hr333 hzr (by omega)
              (fun i hi1 hi2 => hpos i hi1 (by omega)) hgt hhigh
          · have hlow : 8 * (k + 1 + a (k + 1)) + 7 < 6 * (8 * r + 7) := by omega
            by_cases ha0 : a (k + 1) = 0
            · left
              rw [ha0, Nat.add_zero]
              exact h1 r k hr333 hzr (by omega)
                (fun i hi1 hi2 => hpos i hi1 (by omega))
                ⟨j, hj1, hj2, hj_gt⟩ hgt ha0 (by omega)
            · exact h2 r k hr333 hzr (by omega)
                (fun i hi1 hi2 => hpos i hi1 (by omega))
                ⟨j, hj1, hj2, hj_gt⟩ hgt (by omega) hlow
  have hsafe_n := hsafe_all n (by omega) (le_refl n)
  simp only [hzn, Nat.add_zero] at hsafe_n
  rcases hsafe_n with hp | hle
  · exact hp
  · exfalso
    have hmin_ge : 2 ≤ (8 * n + 7).minFac :=
      Nat.Prime.two_le (Nat.minFac_prime (by omega))
    omega

end OMA.R_oeis_a261308_R1_H2_R2
