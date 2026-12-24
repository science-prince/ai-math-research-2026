import OMAStatements.S_oeis_a261308

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

open OMA.S_oeis_a261308

namespace OMA.R_oeis_a261308_R2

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

private lemma unit_run_le_gcd {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hpos : ∀ j, m ≤ j → j < k → 0 < a j)
    (hunit : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (8 * j + 7) = 1)
    (hg : 1 < Nat.gcd (a k) (8 * k + 7)) :
    k - m ≤ Nat.gcd (a k) (8 * k + 7) - 1 := by
  set g := Nat.gcd (a k) (8 * k + 7)
  by_contra hlt
  have hge : g ≤ k - m := by omega
  set j := k - g
  have hmj : m ≤ j := by omega
  have hjk : j < k := by omega
  obtain ⟨ha_k, hc_k⟩ := unit_run_eq hm hmk hpos hunit
  obtain ⟨ha_j, hc_j⟩ := unit_run_eq hm hmj
    (fun i h1 h2 => hpos i h1 (by omega))
    (fun i h1 h2 => hunit i h1 (by omega))
  have haj_eq : a j = a k + g := by omega
  have hcj_eq : 8 * (j + a j) + 7 = 8 * (k + a k) + 7 := by omega
  have hgd_ak : g ∣ a k := Nat.gcd_dvd_left _ _
  have hgd_ck : g ∣ 8 * (k + a k) + 7 := by
    have : g = Nat.gcd (a k) (8 * (k + a k) + 7) := gcd_eq_gcd_cand k
    rw [this]
    exact Nat.gcd_dvd_right _ _
  have hgd_aj : g ∣ a j := by
    rw [haj_eq]
    exact dvd_add hgd_ak (dvd_refl g)
  have hgd_cj : g ∣ 8 * (j + a j) + 7 := by
    rw [hcj_eq]
    exact hgd_ck
  have hgd_gcd : g ∣ Nat.gcd (a j) (8 * j + 7) := by
    rw [gcd_eq_gcd_cand j]
    exact Nat.dvd_gcd hgd_aj hgd_cj
  have h1 : Nat.gcd (a j) (8 * j + 7) = 1 := hunit j hmj hjk
  rw [h1] at hgd_gcd
  have : g ≤ 1 := Nat.le_of_dvd (by omega) hgd_gcd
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

private lemma reset_safe {r : ℕ} (hr : 1 ≤ r) (ha : a r = 0) :
    (8 * (r + 1 + a (r + 1)) + 7).Prime ∨
      (8 * (r + 1 + a (r + 1)) + 7).minFac ≤ a (r + 1) := by
  have har1 : a (r + 1) = 8 * r + 7 := a_step_zero hr ha
  set P := 8 * r + 7
  have hcand : 8 * (r + 1 + a (r + 1)) + 7 = 9 * P + 8 := by omega
  rw [hcand, har1]
  by_cases hp : (9 * P + 8).Prime
  · exact Or.inl hp
  · right
    have hsq : (9 * P + 8).minFac ^ 2 ≤ 9 * P + 8 :=
      Nat.minFac_sq_le_self (by omega) hp
    have hP : 15 ≤ P := by omega
    nlinarith

private lemma unit_step_safe_pos {k : ℕ} (hk : 1 ≤ k) (ha : 0 < a k)
    (hg : Nat.gcd (a k) (8 * k + 7) = 1)
    (hsafe : (8 * (k + a k) + 7).Prime ∨ (8 * (k + a k) + 7).minFac ≤ a k)
    (hpos' : 0 < a (k + 1)) :
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1) := by
  have hstep : a (k + 1) = a k - 1 := by rw [a_step_pos hk ha, hg]
  have hcand : 8 * (k + 1 + a (k + 1)) + 7 = 8 * (k + a k) + 7 := by omega
  rw [hcand]
  rcases hsafe with hp | hle
  · exact Or.inl hp
  · right
    set D := 8 * (k + a k) + 7
    have hne : D.minFac ≠ a k := by
      intro heq
      have h1 : D.minFac ∣ a k := by rw [heq]
      have h2 : D.minFac ∣ D := Nat.minFac_dvd D
      have h3 : D.minFac ∣ Nat.gcd (a k) (8 * k + 7) := by
        rw [gcd_eq_gcd_cand k]
        exact Nat.dvd_gcd h1 h2
      rw [hg] at h3
      have hmin : 2 ≤ D.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
      have : D.minFac ≤ 1 := Nat.le_of_dvd (by omega) h3
      omega
    omega

private lemma unit_step_safe_zero {k : ℕ} (hk : 1 ≤ k) (ha : 0 < a k)
    (hg : Nat.gcd (a k) (8 * k + 7) = 1)
    (hsafe : (8 * (k + a k) + 7).Prime ∨ (8 * (k + a k) + 7).minFac ≤ a k)
    (hz : a (k + 1) = 0) :
    (8 * (k + 1) + 7).Prime := by
  have hstep : a (k + 1) = a k - 1 := by rw [a_step_pos hk ha, hg]
  have hak : a k = 1 := by omega
  have hcand : 8 * (k + a k) + 7 = 8 * (k + 1) + 7 := by omega
  rw [hcand, hak] at hsafe
  rcases hsafe with hp | hle
  · exact hp
  · have hmin : 2 ≤ (8 * (k + 1) + 7).minFac :=
      Nat.Prime.two_le (Nat.minFac_prime (by omega))
    omega

private lemma first_nonunit_safe {r k : ℕ} (hr : 135 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hunit : ∀ j, r < j → j < k → Nat.gcd (a j) (8 * j + 7) = 1)
    (hg : 1 < Nat.gcd (a k) (8 * k + 7)) :
    0 < a (k + 1) ∧
      ((8 * (k + 1 + a (k + 1)) + 7).Prime ∨
        (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1)) := by
  set P := 8 * r + 7
  have hP : 1087 ≤ P := by omega
  have har1 : a (r + 1) = P := a_step_zero (by omega) har
  have hcand0 : 8 * (r + 1 + a (r + 1)) + 7 = 9 * P + 8 := by omega
  obtain ⟨ha_k, hc_k⟩ := unit_run_eq (m := r + 1) (k := k) (by omega) (by omega)
    (fun j h1 h2 => hpos j (by omega) (by omega))
    (fun j h1 h2 => hunit j (by omega) h2)
  rw [har1] at ha_k
  rw [hcand0] at hc_k
  set u := k - (r + 1)
  set g := Nat.gcd (a k) (8 * k + 7)
  have hak_pos : 0 < a k := hpos k hrk (le_refl k)
  have hstep : a (k + 1) = a k - g := a_step_pos (by omega) hak_pos
  have hg_le_ak : g ≤ a k := Nat.gcd_le_left _ hak_pos
  have hg_dvd_D0 : g ∣ 9 * P + 8 := by
    rw [← hc_k]
    have : g = Nat.gcd (a k) (8 * (k + a k) + 7) := gcd_eq_gcd_cand k
    rw [this]
    exact Nat.gcd_dvd_right _ _
  have hD0_not_prime : ¬ (9 * P + 8).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd g hg_dvd_D0 with h1 | hself
    · omega
    · omega
  set q := (9 * P + 8).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hq_sq : q ^ 2 ≤ 9 * P + 8 := Nat.minFac_sq_le_self (by omega) hD0_not_prime
  have hu_le : u ≤ q - 1 := by
    have := unit_run_le_minFac (m := r + 1) (k := k) (by omega) (by omega)
      (fun j h1 h2 => hpos j (by omega) (by omega))
      (fun j h1 h2 => hunit j (by omega) h2)
      (by rw [hcand0]; omega)
    rw [hcand0] at this
    exact this
  have hg_dvd_ak : g ∣ a k := Nat.gcd_dvd_left _ _
  have hg_dvd_9u8 : g ∣ 9 * u + 8 := by
    have hEq : 9 * a k + (9 * u + 8) = 9 * P + 8 := by omega
    have h9ak : g ∣ 9 * a k := dvd_mul_of_dvd_right hg_dvd_ak 9
    exact (Nat.dvd_add_right h9ak).mp (hEq.symm ▸ hg_dvd_D0)
  have hg_le_9u8 : g ≤ 9 * u + 8 := Nat.le_of_dvd (by omega) hg_dvd_9u8
  have hg_le_9q : g ≤ 9 * q - 1 := by omega
  have hP2 : 121 * (9 * P + 8) ≤ (P + 2) * (P + 2) := by
    have : 1087 ≤ P := hP
    nlinarith [this]
  have hq_sq' : q * q ≤ 9 * P + 8 := by simpa [sq] using hq_sq
  have h11q_le : 11 * q ≤ P + 2 := by
    by_contra hlt
    have h1 : (P + 2) * (P + 2) < (11 * q) * (11 * q) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have h2 : (11 * q) * (11 * q) = 121 * (q * q) := by ring
    omega
  have hak1_ge : q ≤ a (k + 1) := by omega
  refine ⟨by omega, ?_⟩
  set D1 := 8 * (k + 1 + a (k + 1)) + 7
  have hD1_le : D1 ≤ 9 * P + 8 := by
    have hc1 := cand_step (by omega : 1 ≤ k) hak_pos
    omega
  by_cases hp1 : D1.Prime
  · exact Or.inl hp1
  · right
    set q1 := D1.minFac
    have hq1_sq : q1 * q1 ≤ 9 * P + 8 := by
      have := le_trans (Nat.minFac_sq_le_self (by omega) hp1) hD1_le
      simpa [sq] using this
    have hq_q1 : q * q1 ≤ 9 * P + 8 := by
      by_cases hqq : q ≤ q1
      · exact le_trans (Nat.mul_le_mul_right q1 hqq) hq1_sq
      · exact le_trans (Nat.mul_le_mul_left q (le_of_not_ge hqq)) hq_sq'
    have h10q_q1 : 10 * q + q1 ≤ P + 2 := by
      by_contra hlt
      have h1 : (P + 2) * (P + 2) < (10 * q + q1) * (10 * q + q1) :=
        Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      have h2 : (10 * q + q1) * (10 * q + q1) = 100 * (q * q) + 20 * (q * q1) + q1 * q1 := by ring
      omega
    omega

private lemma mod15_step_ineq {D g : ℕ} (hg3 : 3 ≤ g) (hg_odd : g % 2 = 1)
    (hdvd : g ∣ D) (hle : 8 * (g - 1) ≤ D) :
    let F : ℕ → ℕ := fun x =>
      match x % 15 with
      | 0 => 4 | 1 => 7 | 2 => 0 | 3 => 3 | 4 => 6
      | 5 => 4 | 6 => 7 | 7 => 5 | 8 => 3 | 9 => 6
      | 10 => 4 | 11 => 2 | 12 => 5 | 13 => 3 | _ => 1
    5 * (2 * g - 1) + F (D - 8 * (g - 1)) ≤ 11 * (g - 1) + F D := by
  intro F
  have hF_le : ∀ x, F x ≤ 7 := by
    intro x
    dsimp only [F]
    have hlt : x % 15 < 15 := Nat.mod_lt x (by omega)
    interval_cases (x % 15) <;> simp
  by_cases hg13 : 13 ≤ g
  · have h1 := hF_le (D - 8 * (g - 1))
    omega
  · set R := D - 8 * (g - 1)
    have hD_eq : D = R + 8 * (g - 1) := by omega
    have hR_lt : R % 15 < 15 := Nat.mod_lt R (by omega)
    have hg_cases : g = 3 ∨ g = 5 ∨ g = 7 ∨ g = 9 ∨ g = 11 := by omega
    rcases hg_cases with rfl | rfl | rfl | rfl | rfl
    · have hD3 : D % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hD_mod : D % 15 = (R % 15 + 1) % 15 := by omega
      dsimp only [F]
      rw [hD_mod]
      interval_cases hR : R % 15 <;> simp_all <;> omega
    · have hD5 : D % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hD_mod : D % 15 = (R % 15 + 2) % 15 := by omega
      dsimp only [F]
      rw [hD_mod]
      interval_cases hR : R % 15 <;> simp_all <;> omega
    · have hD_mod : D % 15 = (R % 15 + 3) % 15 := by omega
      dsimp only [F]
      rw [hD_mod]
      interval_cases hR : R % 15 <;> simp_all
    · have hD3 : D % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 3 ∣ 9) hdvd)
      have hD_mod : D % 15 = (R % 15 + 4) % 15 := by omega
      dsimp only [F]
      rw [hD_mod]
      interval_cases hR : R % 15 <;> simp_all
    · have hD_mod : D % 15 = (R % 15 + 5) % 15 := by omega
      dsimp only [F]
      rw [hD_mod]
      interval_cases hR : R % 15 <;> simp_all

private lemma telescoping_potential_bound {r : ℕ} (hr : 1 ≤ r) (har : a r = 0) :
    let F : ℕ → ℕ := fun x =>
      match x % 15 with
      | 0 => 4 | 1 => 7 | 2 => 0 | 3 => 3 | 4 => 6
      | 5 => 4 | 6 => 7 | 7 => 5 | 8 => 3 | 9 => 6
      | 10 => 4 | 11 => 2 | 12 => 5 | 13 => 3 | _ => 1
    ∀ n : ℕ, r < n →
      (∀ j, r < j → j < n → 0 < a j) →
      (n = r + 1 ∨ 1 < Nat.gcd (a (n - 1)) (8 * (n - 1) + 7)) →
      40 * (8 * r + 7) + 11 * (8 * (n + a n) + 7) + 8 * F (8 * (n + a n) + 7) ≤
        40 * a n + 11 * (9 * (8 * r + 7) + 8) + 8 * F (9 * (8 * r + 7) + 8) := by
  intro F n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hrn hpos hpost
    have har1 : a (r + 1) = 8 * r + 7 := a_step_zero hr har
    have hcand0 : 8 * (r + 1 + a (r + 1)) + 7 = 9 * (8 * r + 7) + 8 := by omega
    rcases hpost with rfl | hgn
    · rw [hcand0, har1]
    · set k := n - 1
      have hn_eq : n = k + 1 := by omega
      by_cases hkr : k = r
      · have hnr : n = r + 1 := by omega
        rw [hnr, hcand0, har1]
      · have hrk : r < k := by omega
        have hS_ne : (Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
            (Finset.Icc (r + 1) k)).Nonempty := by
          refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, by omega, Or.inl rfl⟩⟩
        set S := Finset.filter (fun m => r < m ∧ (m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7)))
            (Finset.Icc (r + 1) k)
        set m := S.max' hS_ne
        have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
        have hm_icc : r + 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
        have hm_post : m = r + 1 ∨ 1 < Nat.gcd (a (m - 1)) (8 * (m - 1) + 7) :=
          (Finset.mem_filter.mp hm_mem).2.2
        have hih := ih m (by omega) (by omega)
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
        have hu_le : k - m ≤ Nat.gcd (a k) (8 * k + 7) - 1 :=
          unit_run_le_gcd (by omega : 1 ≤ m) hm_icc.2
            (fun j h1 h2 => hpos j (by omega) (by omega)) hunit hgn
        set g := Nat.gcd (a k) (8 * k + 7)
        have hg_odd : g % 2 = 1 := gcd_odd k
        have hg3 : 3 ≤ g := by omega
        have hak_pos : 0 < a k := hpos k hrk (by omega)
        have hstep : a n = a k - g := by
          rw [hn_eq]
          exact a_step_pos (by omega) hak_pos
        have hg_le_ak : g ≤ a k := Nat.gcd_le_left _ hak_pos
        have hcand_k1 : (8 * (n + a n) + 7) + 8 * (g - 1) = 8 * (m + a m) + 7 := by
          have hc1 := cand_step (by omega : 1 ≤ k) hak_pos
          rw [← hn_eq] at hc1
          omega
        have hg_dvd_Dm : g ∣ 8 * (m + a m) + 7 := by
          rw [← hc_k]
          have : g = Nat.gcd (a k) (8 * (k + a k) + 7) := gcd_eq_gcd_cand k
          rw [this]
          exact Nat.gcd_dvd_right _ _
        have hstep_F := mod15_step_ineq hg3 hg_odd hg_dvd_Dm (by omega : 8 * (g - 1) ≤ 8 * (m + a m) + 7)
        have hsub_eq : 8 * (m + a m) + 7 - 8 * (g - 1) = 8 * (n + a n) + 7 := by omega
        rw [hsub_eq] at hstep_F
        change 5 * (2 * g - 1) + F (8 * (n + a n) + 7) ≤ 11 * (g - 1) + F (8 * (m + a m) + 7) at hstep_F
        have ham_le : a m ≤ a n + (2 * g - 1) := by omega
        omega

private lemma post_jump_linear_bound {r k : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7)) :
    11 * (8 * (k + 1 + a (k + 1)) + 7) ≤ 59 * (8 * r + 7) + 40 * a (k + 1) + 144 := by
  have h := telescoping_potential_bound hr har (k + 1) (by omega)
    (fun j h1 h2 => hpos j h1 (by omega))
    (Or.inr (by simpa using hgk))
  dsimp only at h
  set x := (9 * (8 * r + 7) + 8) % 15
  have hx : x < 15 := Nat.mod_lt _ (by omega)
  have hF_le : (match x with
      | 0 => 4 | 1 => 7 | 2 => 0 | 3 => 3 | 4 => 6
      | 5 => 4 | 6 => 7 | 7 => 5 | 8 => 3 | 9 => 6
      | 10 => 4 | 11 => 2 | 12 => 5 | 13 => 3 | _ => 1) ≤ 7 := by
    interval_cases x <;> decide
  omega

private lemma post_jump_safe_of_high_cand {r k : ℕ} (hr : 1 ≤ r) (har : a r = 0) (hrk : r < k)
    (hpos : ∀ j, r < j → j ≤ k → 0 < a j)
    (hgk : 1 < Nat.gcd (a k) (8 * k + 7))
    (hhigh : 59 * (8 * r + 7) + 40 * (Nat.sqrt (9 * (8 * r + 7) + 8) + 1) + 144 ≤
      11 * (8 * (k + 1 + a (k + 1)) + 7)) :
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1) := by
  set P := 8 * r + 7
  set D' := 8 * (k + 1 + a (k + 1)) + 7
  have hlin := post_jump_linear_bound hr har hrk hpos hgk
  have hD'_le : D' ≤ 9 * P + 8 := by
    have hmon : ∀ j, r < j → j ≤ k + 1 → 8 * (j + a j) + 7 ≤ 9 * P + 8 := by
      intro j hrj hjk1
      induction j, hrj using Nat.le_induction with
      | base =>
        change 8 * (r + 1 + a (r + 1)) + 7 ≤ 9 * P + 8
        have har1 : a (r + 1) = P := a_step_zero hr har
        omega
      | succ j hrj ih =>
        have ih' := ih (by omega)
        have hc := cand_step (by omega : 1 ≤ j) (hpos j (by omega) (by omega))
        omega
    exact hmon (k + 1) (by omega) (le_refl _)
  by_cases hp : D'.Prime
  · exact Or.inl hp
  · right
    have hsq : D'.minFac ^ 2 ≤ 9 * P + 8 :=
      le_trans (Nat.minFac_sq_le_self (by omega) hp) hD'_le
    have hmf_le : D'.minFac ≤ Nat.sqrt (9 * P + 8) := by
      rw [Nat.le_sqrt]
      simpa [sq] using hsq
    omega

private lemma small_range_20 :
    a 20 = 0 ∧ ∀ n, 1 ≤ n → n ≤ 20 → a n = 0 → (8 * n + 7).Prime := by
  refine ⟨by decide, ?_⟩
  intro n h1 h20 haz
  interval_cases n
  all_goals (try exact absurd haz (by decide))
  all_goals norm_num

private lemma range_20_to_188 :
    a 188 = 0 ∧ (8 * 188 + 7).Prime ∧ ∀ n, 20 < n → n < 188 → 0 < a n := by
  have h1511 : Nat.Prime 1511 := by norm_num
  have ha20 : a 20 = 0 := small_range_20.1
  have ha21 : a 21 = 167 := a_step_zero (by omega) ha20
  have hlin : ∀ i, i ≤ 167 → a (21 + i) = 167 - i := by
    intro i hi
    induction i with
    | zero => simpa using ha21
    | succ i ih =>
      have hai : a (21 + i) = 167 - i := ih (by omega)
      have hpos : 0 < a (21 + i) := by omega
      have hcand : 8 * ((21 + i) + a (21 + i)) + 7 = 1511 := by omega
      have hgcd : Nat.gcd (a (21 + i)) (8 * (21 + i) + 7) = 1 := by
        rw [gcd_eq_gcd_cand (21 + i), hcand, Nat.gcd_comm]
        exact h1511.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hstep := a_step_pos (by omega : 1 ≤ 21 + i) hpos
      rw [hgcd, hai] at hstep
      omega
  refine ⟨by simpa using hlin 167 (le_refl 167), by norm_num, ?_⟩
  intro n h1 h2
  have := hlin (n - 21) (by omega)
  have hEq : 21 + (n - 21) = n := by omega
  rw [hEq] at this
  omega

/-- Direct zero landings at a second-or-later nonunit decrement in a reset interval
starting at `r ≥ 188` satisfy the mod-15 potential bound
`11 * (8 * (k + 1) + 7) ≤ 59 * (8 * r + 7) + 144`, and must land on a prime
`8 * (k + 1) + 7`. -/
def H1 : Prop :=
  ∀ r k : ℕ, 188 ≤ r → a r = 0 → r < k →
    (∀ j, r < j → j ≤ k → 0 < a j) →
    (∃ m, r < m ∧ m < k ∧ 1 < Nat.gcd (a m) (8 * m + 7)) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    a (k + 1) = 0 →
    11 * (8 * (k + 1) + 7) ≤ 59 * (8 * r + 7) + 144 →
    (8 * (k + 1) + 7).Prime

/-- Nonzero post-jump states at a second-or-later nonunit decrement in a reset
interval starting at `r ≥ 188` whose candidate `D' = 8 * (k + 1 + a (k + 1)) + 7`
lies below the mod-15 potential threshold
`11 * D' < 59 * P + 40 * (Nat.sqrt (9 * P + 8) + 1) + 144`
preserve the safety invariant `D'.Prime ∨ D'.minFac ≤ a (k + 1)`. -/
def H2 : Prop :=
  ∀ r k : ℕ, 188 ≤ r → a r = 0 → r < k →
    (∀ j, r < j → j ≤ k → 0 < a j) →
    (∃ m, r < m ∧ m < k ∧ 1 < Nat.gcd (a m) (8 * m + 7)) →
    1 < Nat.gcd (a k) (8 * k + 7) →
    0 < a (k + 1) →
    11 * (8 * (k + 1 + a (k + 1)) + 7) <
      59 * (8 * r + 7) + 40 * (Nat.sqrt (9 * (8 * r + 7) + 8) + 1) + 144 →
    (8 * (k + 1 + a (k + 1)) + 7).Prime ∨
      (8 * (k + 1 + a (k + 1)) + 7).minFac ≤ a (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261308.main := by
  intro h1 h2 n hn han
  by_cases hle20 : n ≤ 20
  · exact small_range_20.2 n hn hle20 han
  · by_cases hlt188 : n < 188
    · exact absurd han (Nat.ne_of_gt (range_20_to_188.2.2 n (by omega) hlt188))
    · by_cases heq188 : n = 188
      · subst heq188
        exact range_20_to_188.2.1
      · have hgt188 : 188 < n := by omega
        set Z := Finset.filter (fun r => a r = 0) (Finset.Ico 188 n)
        have hZ_ne : Z.Nonempty :=
          ⟨188, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, hgt188⟩, range_20_to_188.1⟩⟩
        set r := Z.max' hZ_ne
        have hr_mem : r ∈ Z := Finset.max'_mem Z hZ_ne
        have hr_ge : 188 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1).1
        have hr_lt : r < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1).2
        have har : a r = 0 := (Finset.mem_filter.mp hr_mem).2
        have hpos_int : ∀ j, r < j → j < n → 0 < a j := by
          intro j h1j h2j
          by_contra h0
          have haj0 : a j = 0 := by omega
          have hj_mem : j ∈ Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2j⟩, haj0⟩
          have : j ≤ r := Finset.le_max' Z j hj_mem
          omega
        have hinv : ∀ j, r < j → j < n →
            (8 * (j + a j) + 7).Prime ∨ (8 * (j + a j) + 7).minFac ≤ a j := by
          intro j hrj hjn
          induction j, hrj using Nat.le_induction with
          | base => exact reset_safe (by omega) har
          | succ k hrk ih =>
            have ih' := ih (by omega)
            have hak_pos : 0 < a k := hpos_int k (by omega) (by omega)
            have hak1_pos : 0 < a (k + 1) := hpos_int (k + 1) (by omega) hjn
            by_cases hgk1 : Nat.gcd (a k) (8 * k + 7) = 1
            · exact unit_step_safe_pos (by omega) hak_pos hgk1 ih' hak1_pos
            · have hgk_gt : 1 < Nat.gcd (a k) (8 * k + 7) := by
                have := gcd_pos k
                omega
              by_cases hprev : ∃ m, r < m ∧ m < k ∧ 1 < Nat.gcd (a m) (8 * m + 7)
              · by_cases hlow : 11 * (8 * (k + 1 + a (k + 1)) + 7) <
                    59 * (8 * r + 7) + 40 * (Nat.sqrt (9 * (8 * r + 7) + 8) + 1) + 144
                · exact h2 r k hr_ge har (by omega)
                    (fun j h1j h2j => hpos_int j h1j (by omega))
                    hprev hgk_gt hak1_pos hlow
                · exact post_jump_safe_of_high_cand (by omega) har (by omega)
                    (fun j h1j h2j => hpos_int j h1j (by omega))
                    hgk_gt (by omega)
              · have hunit_prev : ∀ j, r < j → j < k → Nat.gcd (a j) (8 * j + 7) = 1 := by
                  intro j h1j h2j
                  have hpj := gcd_pos j
                  by_contra hne
                  exact hprev ⟨j, h1j, h2j, by omega⟩
                exact (first_nonunit_safe (by omega) har (by omega)
                  (fun j h1j h2j => hpos_int j h1j (by omega))
                  hunit_prev hgk_gt).2
        set k := n - 1
        have hn_eq : n = k + 1 := by omega
        by_cases hkr : k = r
        · have har1 : a (r + 1) = 8 * r + 7 := a_step_zero (by omega) har
          rw [hn_eq, hkr, har1] at han
          omega
        · have hrk : r < k := by omega
          have hak_pos : 0 < a k := hpos_int k hrk (by omega)
          have hsafe_k := hinv k hrk (by omega)
          rw [hn_eq] at han ⊢
          by_cases hgk1 : Nat.gcd (a k) (8 * k + 7) = 1
          · exact unit_step_safe_zero (by omega) hak_pos hgk1 hsafe_k han
          · have hgk_gt : 1 < Nat.gcd (a k) (8 * k + 7) := by
              have := gcd_pos k
              omega
            by_cases hprev : ∃ m, r < m ∧ m < k ∧ 1 < Nat.gcd (a m) (8 * m + 7)
            · have hlin := post_jump_linear_bound (by omega) har hrk
                (fun j h1j h2j => hpos_int j h1j (by omega)) hgk_gt
              rw [han] at hlin
              exact h1 r k hr_ge har hrk
                (fun j h1j h2j => hpos_int j h1j (by omega))
                hprev hgk_gt han (by omega)
            · have hunit_prev : ∀ j, r < j → j < k → Nat.gcd (a j) (8 * j + 7) = 1 := by
                intro j h1j h2j
                have hpj := gcd_pos j
                by_contra hne
                exact hprev ⟨j, h1j, h2j, by omega⟩
              have hpos_k1 := (first_nonunit_safe (by omega) har hrk
                (fun j h1j h2j => hpos_int j h1j (by omega))
                hunit_prev hgk_gt).1
              omega

end OMA.R_oeis_a261308_R2
