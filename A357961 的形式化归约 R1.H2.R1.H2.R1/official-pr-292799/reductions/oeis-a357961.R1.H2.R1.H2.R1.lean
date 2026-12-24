import OMAReductions.R_oeis_a357961_R1_H2_R1
import Mathlib

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction oeis-a357961.R1.H2.R1.H2.R1: Bijectivity, hole-exit conservation, strict-descent invariants, and escaping local-minimum reduction

We establish unconditionally for OEIS A357961 (`a`):
1. **Full Surjectivity / Bijectivity (`a_surj`)**: `a` is a bijection on `ℕ_{≥ 1}`, proved from
   `a_inj` and `a_le_add_log` via a weight-2 counting contradiction.
2. **Exact Hole-Exit Conservation & Cut-Capacity Bound (`holes_card_eq_exit_card`, `exit_card_le_log`)**:
   For every threshold `B ≥ 1`, the number of unused holes in `[1, B]` after step `B` equals the
   number of escaping indices `x ∈ [1, B]` with `B < a x`, and both are at most `Nat.log 2 B`.
3. **Exact Strict-Descent Hole Characterization (`a_lt_self_iff_weight_le_holes`,
   `weight_pred_le_log_of_descent`)**: For every `z ≥ 2`, `a z < z` holds if and only if
   `weight (a (z - 1))` is at most the number of unused holes in `[1, z - 1]` before step `z`,
   which in particular forces `weight (a (z - 1)) ≤ Nat.log 2 (z - 1)`.
4. **Unbounded Orbit Structure (`unbounded_orbit_inj`, `unbounded_orbit_diverges`,
   `unbounded_orbit_last_exit`, `unbounded_descent_has_escaping_local_min`)**: Any unbounded
   forward orbit from a strict descent vertex `a z < z` diverges to `∞`, crosses every threshold
   `B ≥ z` via a last exit in the `≤ Nat.log 2 B`-capacity exit set, and visits a strict local
   minimum `m ≥ 4` with `m < a m ≤ m + Nat.log 2 m` and descent preimage `p > m` (`a p = m`)
   that never returns to `[1, m]`.
5. **Logical Equivalence with the Full Conjecture (`H2_iff_full_conjecture`)**: Using `a_surj`,
   `OMA.R_oeis_a357961_R1_H2_R1.H2` is logically equivalent to the full finite-cycles conjecture
   `OMA.S_oeis_a357961.main`.

We reduce `OMA.R_oeis_a357961_R1_H2_R1.H2` to returning to `[1, m]` from such strict local minima,
partitioned by the parity of the descent-predecessor Hamming weight `weight (a (p - 1))`:
* `H1`: Strict local minima `m ≥ 4` whose descent preimage `p > m` has `Even (weight (a (p - 1)))`
  eventually return to `[1, m]`.
* `H2`: Strict local minima `m ≥ 4` whose descent preimage `p > m` has `Odd (weight (a (p - 1)))`
  eventually return to `[1, m]`.
-/

namespace OMA.R_oeis_a357961_R1_H2_R1_H2_R1

open OMA.S_oeis_a357961
open OMA.R_oeis_a357961_R1_H2_R1

private lemma terms_mem_iff (k x : ℕ) :
    x ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = x := by
  induction k with
  | zero =>
    constructor
    · intro hx
      simp only [terms, List.mem_singleton] at hx
      exact ⟨1, le_rfl, le_rfl, hx.symm⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      simp [terms, a_one]
  | succ k ih =>
    simp only [terms, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨k + 2, by omega, le_rfl, a_succ_eq_next k⟩
      · obtain ⟨i, hi1, hi2, rfl⟩ := ih.mp hx
        exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      rcases eq_or_lt_of_le hi2 with rfl | hlt
      · left
        exact a_succ_eq_next k
      · right
        exact ih.mpr ⟨i, hi1, by omega, rfl⟩

private lemma terms_mono {k₁ k₂ x : ℕ} (hk : k₁ ≤ k₂) (hx : x ∈ terms k₁) : x ∈ terms k₂ := by
  obtain ⟨i, hi1, hi2, rfl⟩ := (terms_mem_iff k₁ x).mp hx
  exact (terms_mem_iff k₂ (a i)).mpr ⟨i, hi1, by omega, rfl⟩

private lemma exists_terms_cover (F : Finset ℕ) (hF : ∀ x ∈ F, ∃ n : ℕ, 1 ≤ n ∧ a n = x) :
    ∃ N : ℕ, ∀ x ∈ F, x ∈ terms N := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert y s hy ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    obtain ⟨n, hn1, hna⟩ := hF y (Finset.mem_insert_self y s)
    refine ⟨max N₁ (n - 1), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact (terms_mem_iff _ _).mpr ⟨n, hn1, by omega, hna⟩
    · exact terms_mono (le_max_left _ _) (hN₁ x hxs)

private lemma weight_two_mul (m : ℕ) : weight (2 * m) = weight m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [weight]
  · unfold weight
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m)]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)]

private lemma weight_two_mul_add_one (m : ℕ) : weight (2 * m + 1) = weight m + 1 := by
  unfold weight
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m + 1)]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, List.sum_cons]
  omega

private lemma weight_pow_two (r : ℕ) : weight (2 ^ r) = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ', weight_two_mul, ih]

private lemma weight_two_pow_mul (i m : ℕ) : weight (2 ^ i * m) = weight m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, weight_two_mul, ih]

private lemma weight_two_pow_add {i j : ℕ} (hij : i < j) : weight (2 ^ i + 2 ^ j) = 2 := by
  have hd : j = i + (j - i) := by omega
  have hfac : 2 ^ i + 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1) + 1) := by
    have hpow : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by
      rw [← pow_succ', show j - i - 1 + 1 = j - i by omega, ← pow_add, ← hd]
    linarith
  rw [hfac, weight_two_pow_mul, weight_two_mul_add_one, weight_pow_two]

private lemma two_pow_add_inj {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : 2 ^ i₁ + 2 ^ j₁ = 2 ^ i₂ + 2 ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' : 2 ^ i₁ < 2 ^ j₁ := Nat.pow_lt_pow_right (by norm_num) h1
      have h2' : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt' : 2 ^ i₁ + 2 ^ j₁ < 2 ^ j₂ := by linarith
      have hge' : 2 ^ j₂ ≤ 2 ^ i₂ + 2 ^ j₂ := Nat.le_add_left _ _
      linarith
    · have h1' : 2 ^ i₂ < 2 ^ j₂ := Nat.pow_lt_pow_right (by norm_num) h2
      have h2' : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt' : 2 ^ i₂ + 2 ^ j₂ < 2 ^ j₁ := by linarith
      have hge' : 2 ^ j₁ ≤ 2 ^ i₁ + 2 ^ j₁ := Nat.le_add_left _ _
      linarith
  subst hj
  have hi : 2 ^ i₁ = 2 ^ i₂ := by omega
  exact ⟨(Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hi, rfl⟩

private lemma card_pairs_lt (m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)).card = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2) =
          ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)) ∪
          (Finset.range m).image (fun i => (i, m)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjm
        · right; exact ⟨i, hij, rfl, rfl⟩
        · left; exact ⟨⟨by omega, hjm⟩, hij⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, by omega⟩, hi'⟩
    have hdisj : Disjoint
        ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2))
        ((Finset.range m).image (fun i => (i, m))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      obtain ⟨i', _, _, rfl⟩ := h2
      omega
    have himg : ((Finset.range m).image (fun i => (i, m))).card = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, himg]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
        have heven : 2 ∣ (k + 1) * k := by
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨(k + 1) * r, by nlinarith⟩
          · exact ⟨(r + 1) * k, by nlinarith⟩
        obtain ⟨q, hq⟩ := heven
        have hq2 : (k + 2) * (k + 1) = 2 * (q + (k + 1)) := by linarith
        rw [hq, hq2, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
      simpa [Nat.add_sub_cancel] using h1

private lemma card_weight_two_ge (m : ℕ) :
    m * (m - 1) / 2 ≤ ((Finset.Icc 1 (2 ^ m)).filter (fun x => weight x = 2)).card := by
  classical
  let P : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 + 2 ^ p.2
  have hinj : Set.InjOn f P := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have ⟨h1, h2⟩ := two_pow_add_inj hp₁.2 hp₂.2 hfeq
    exact Prod.ext h1 h2
  have hsub : P.image f ⊆ (Finset.Icc 1 (2 ^ m)).filter (fun x => weight x = 2) := by
    intro x hx
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc, f]
    have hpos_i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    refine ⟨⟨Nat.le_add_right_of_le hpos_i, ?_⟩, weight_two_pow_add hp.2⟩
    have h1 : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hp.2
    have h2 : 2 * 2 ^ j ≤ 2 ^ m := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc m * (m - 1) / 2 = P.card := (card_pairs_lt m).symm
    _ = (P.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 (2 ^ m)).filter (fun x => weight x = 2)).card := Finset.card_le_card hsub

private lemma quad_gt (N : ℕ) : N + (2 * N + 6) < (2 * N + 6) * (2 * N + 6 - 1) / 2 := by
  have hprod : (2 * N + 6) * (2 * N + 6 - 1) = 2 * ((N + 3) * (2 * N + 5)) := by
    have : 2 * N + 6 - 1 = 2 * N + 5 := by omega
    rw [this]
    ring
  rw [hprod, Nat.mul_div_right _ (by norm_num)]
  nlinarith

/-- Every positive integer appears in OEIS A357961 (`a` is surjective on `ℕ_{≥ 1}`). -/
theorem a_surj (y : ℕ) (hy : 1 ≤ y) : ∃ n : ℕ, 1 ≤ n ∧ a n = y := by
  classical
  by_contra hnot
  have hex : ∃ s : ℕ, 1 ≤ s ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s := ⟨y, hy, fun n hn h => hnot ⟨n, hn, h⟩⟩
  let s₁ := Nat.find hex
  have hs₁ : 1 ≤ s₁ ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s₁ := Nat.find_spec hex
  have hs₁_min : ∀ x : ℕ, 1 ≤ x → x < s₁ → ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
    intro x hx1 hxs
    by_contra hxnot
    exact Nat.find_min hex hxs ⟨hx1, fun n hn h => hxnot ⟨n, hn, h⟩⟩
  obtain ⟨N₁, hN₁⟩ := exists_terms_cover (Finset.Ico 1 s₁) (fun x hx => by
    simp only [Finset.mem_Ico] at hx
    exact hs₁_min x hx.1 hx.2)
  have hno_w1 : ∀ n : ℕ, N₁ + 1 ≤ n → weight (a n) ≠ 1 := by
    intro n hn hw1
    let P : ℕ → Prop := fun m => 0 < m ∧ m ∉ terms (n - 1)
    have hcount0 : Nat.count P s₁ = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm ⟨hm0, hmn⟩
      have hms : m < s₁ := Finset.mem_range.mp hm
      have hmem : m ∈ terms N₁ := hN₁ m (Finset.mem_Ico.mpr ⟨by omega, hms⟩)
      exact hmn (terms_mono (by omega : N₁ ≤ n - 1) hmem)
    have hs₁_not : s₁ ∉ terms (n - 1) := by
      intro hmem
      obtain ⟨i, hi1, _, hia⟩ := (terms_mem_iff (n - 1) s₁).mp hmem
      exact hs₁.2 i hi1 hia
    have hnth : Nat.nth P 0 = s₁ := by
      have h := Nat.nth_count (p := P) (n := s₁) ⟨by omega, hs₁_not⟩
      rwa [hcount0] at h
    have ha_next : a (n + 1) = s₁ := by
      have hn2 : n + 1 = (n - 1) + 2 := by omega
      rw [hn2, a_succ_eq_next]
      unfold next
      have hhead : (terms (n - 1)).headD 0 = a n := by simp [a]
      rw [hhead, hw1]
      exact hnth
    exact hs₁.2 (n + 1) (by omega) ha_next
  have hex2 : ∃ s : ℕ, s₁ < s ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s := by
    let r := s₁ + (N₁ + 1) + Nat.log 2 (N₁ + 1) + 2
    refine ⟨2 ^ r, ?_, fun n hn hna => ?_⟩
    · have : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    · by_cases hle : n ≤ N₁ + 1
      · have hbound := a_le_add_log n hn
        have hlogm : Nat.log 2 n ≤ Nat.log 2 (N₁ + 1) := Nat.log_mono_right hle
        have hpow : r < 2 ^ r := Nat.lt_two_pow_self
        omega
      · have hw1 : weight (a n) = 1 := by rw [hna]; exact weight_pow_two r
        exact hno_w1 n (by omega) hw1
  let s₂ := Nat.find hex2
  have hs₂ : s₁ < s₂ ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s₂ := Nat.find_spec hex2
  have hs₂_min : ∀ x : ℕ, 1 ≤ x → x < s₂ → x ≠ s₁ → ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
    intro x hx1 hxs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs₁_min x hx1 hlt
    · by_contra hxnot
      exact Nat.find_min hex2 hxs ⟨hgt, fun n hn h => hxnot ⟨n, hn, h⟩⟩
  obtain ⟨N₂', hN₂'⟩ := exists_terms_cover ((Finset.Ico 1 s₂).erase s₁) (fun x hx => by
    simp only [Finset.mem_erase, Finset.mem_Ico] at hx
    exact hs₂_min x hx.2.1 hx.2.2 hx.1)
  let N₂ := max N₁ N₂'
  have hno_w2 : ∀ n : ℕ, N₂ + 1 ≤ n → weight (a n) ≠ 2 := by
    intro n hn hw2
    let P : ℕ → Prop := fun m => 0 < m ∧ m ∉ terms (n - 1)
    have hs₁_not : s₁ ∉ terms (n - 1) := by
      intro hmem
      obtain ⟨i, hi1, _, hia⟩ := (terms_mem_iff (n - 1) s₁).mp hmem
      exact hs₁.2 i hi1 hia
    have hs₂_not : s₂ ∉ terms (n - 1) := by
      intro hmem
      obtain ⟨i, hi1, _, hia⟩ := (terms_mem_iff (n - 1) s₂).mp hmem
      exact hs₂.2 i hi1 hia
    have hfilter_eq : (Finset.range s₂).filter P = {s₁} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, P]
      constructor
      · rintro ⟨hms, hm0, hmn⟩
        by_contra hne
        have hmem : m ∈ terms N₂' :=
          hN₂' m (Finset.mem_erase.mpr ⟨hne, Finset.mem_Ico.mpr ⟨by omega, hms⟩⟩)
        exact hmn (terms_mono (by omega : N₂' ≤ n - 1) hmem)
      · rintro rfl
        exact ⟨hs₂.1, by omega, hs₁_not⟩
    have hcount1 : Nat.count P s₂ = 1 := by
      rw [Nat.count_eq_card_filter_range, hfilter_eq, Finset.card_singleton]
    have hnth : Nat.nth P 1 = s₂ := by
      have h := Nat.nth_count (p := P) (n := s₂) ⟨by omega, hs₂_not⟩
      rwa [hcount1] at h
    have ha_next : a (n + 1) = s₂ := by
      have hn2 : n + 1 = (n - 1) + 2 := by omega
      rw [hn2, a_succ_eq_next]
      unfold next
      have hhead : (terms (n - 1)).headD 0 = a n := by simp [a]
      rw [hhead, hw2]
      exact hnth
    exact hs₂.2 (n + 1) (by omega) ha_next
  set m := 2 * N₂ + 6
  set I := Finset.Icc 1 (2 ^ m)
  set Im := I.image a
  set W₂ := I.filter (fun x => weight x = 2)
  have hIm_card : Im.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (fun i hi j hj h =>
      a_inj (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 h)]
    simp
  have hIm_sub : Im ⊆ Finset.Icc 1 (2 ^ m + m) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [I, Finset.mem_Icc] at hi ⊢
    have hlogi : Nat.log 2 i ≤ m := by
      calc Nat.log 2 i ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hi.2
        _ = m := Nat.log_pow (by norm_num) m
    have hdisp := a_le_add_log i hi.1
    exact ⟨a_pos i hi.1, by omega⟩
  have hmiss_le : (I \ Im).card ≤ m := by
    have hdisj : Disjoint Im (I \ Im) := Finset.disjoint_sdiff
    have hunion : Im ∪ (I \ Im) ⊆ Finset.Icc 1 (2 ^ m + m) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hIm_sub h1
      · have hxI := (Finset.mem_sdiff.mp h2).1
        simp only [I, Finset.mem_Icc] at hxI ⊢
        omega
    have hcard_le : (Im ∪ (I \ Im)).card ≤ (Finset.Icc 1 (2 ^ m + m)).card :=
      Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hIm_card] at hcard_le
    simp only [Nat.card_Icc] at hcard_le
    omega
  have hW₂_inter : (W₂ ∩ Im).card ≤ N₂ := by
    have hsub : W₂ ∩ Im ⊆ (Finset.Icc 1 N₂).image a := by
      intro x hx
      obtain ⟨hxW, hxIm⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxIm
      have hw2 : weight (a i) = 2 := (Finset.mem_filter.mp hxW).2
      have hiN : i ≤ N₂ := by
        by_contra hgt
        exact hno_w2 i (by omega) hw2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hiN⟩, rfl⟩
    calc (W₂ ∩ Im).card ≤ ((Finset.Icc 1 N₂).image a).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 N₂).card := Finset.card_image_le
      _ = N₂ := by simp
  have hW₂_diff : (W₂ \ Im).card ≤ m :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl)).trans
      hmiss_le
  have hW₂_ub : W₂.card ≤ N₂ + m := by
    have hsplit : (W₂ \ Im).card + (W₂ ∩ Im).card = W₂.card :=
      Finset.card_sdiff_add_card_inter W₂ Im
    omega
  have hW₂_lb : m * (m - 1) / 2 ≤ W₂.card := card_weight_two_ge m
  have hquad : N₂ + m < m * (m - 1) / 2 := quad_gt N₂
  omega

/-- Exact hole-exit conservation: for every `B ≥ 1`, the number of unused integers in `[1, B]`
after step `B` equals the number of indices in `[1, B]` mapping above `B`. -/
theorem holes_card_eq_exit_card (B : ℕ) (hB : 1 ≤ B) :
    ((Finset.Icc 1 B).filter (fun u => u ∉ terms (B - 1))).card =
      ((Finset.Icc 1 B).filter (fun x => B < a x)).card := by
  classical
  let I : Finset ℕ := Finset.Icc 1 B
  let H : Finset ℕ := I.filter (fun u => u ∉ terms (B - 1))
  let U : Finset ℕ := I.filter (fun u => u ∈ terms (B - 1))
  let E : Finset ℕ := I.filter (fun x => B < a x)
  let S : Finset ℕ := I.filter (fun x => ¬ B < a x)
  have hHU : H.card + U.card = I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun u => u ∈ terms (B - 1))
    simpa [H, U, add_comm] using h
  have hES : E.card + S.card = I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun x => B < a x)
    simpa [E, S] using h
  have himg : S.image a = U := by
    ext u
    simp only [Finset.mem_image, S, U, I, Finset.mem_filter, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨x, ⟨⟨hx1, hxB⟩, haxB⟩, rfl⟩
      refine ⟨⟨a_pos x hx1, haxB⟩, ?_⟩
      exact (terms_mem_iff (B - 1) (a x)).mpr ⟨x, hx1, by omega, rfl⟩
    · rintro ⟨⟨hu1, huB⟩, humem⟩
      obtain ⟨x, hx1, hxB, hax⟩ := (terms_mem_iff (B - 1) u).mp humem
      exact ⟨x, ⟨⟨hx1, by omega⟩, by omega⟩, hax⟩
  have hinj : Set.InjOn a S := by
    intro i hi j hj h
    simp only [Finset.mem_coe, S, I, Finset.mem_filter, Finset.mem_Icc] at hi hj
    exact a_inj hi.1.1 hj.1.1 h
  have hSU : S.card = U.card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  change H.card = E.card
  omega

/-- Cut-capacity bound: at most `Nat.log 2 B` indices in `[1, B]` map above `B`. -/
theorem exit_card_le_log (B : ℕ) :
    ((Finset.Icc 1 B).filter (fun x => B < a x)).card ≤ Nat.log 2 B := by
  classical
  let E := (Finset.Icc 1 B).filter (fun x => B < a x)
  have hsub : E.image a ⊆ Finset.Ioc B (B + Nat.log 2 B) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [E, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_Ioc]
    have hlog : Nat.log 2 x ≤ Nat.log 2 B := Nat.log_mono_right hx.1.2
    have hdisp := a_le_add_log x hx.1.1
    exact ⟨hx.2, by omega⟩
  have hinj : Set.InjOn a E := fun i hi j hj h =>
    a_inj (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 h
  calc E.card = (E.image a).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ioc B (B + Nat.log 2 B)).card := Finset.card_le_card hsub
    _ = Nat.log 2 B := by simp

/-- Exact strict-descent hole characterization: for every `z ≥ 2`, `a z < z` if and only if
`weight (a (z - 1))` is at most the number of unused integers in `[1, z - 1]` before step `z`. -/
theorem a_lt_self_iff_weight_le_holes (z : ℕ) (hz : 2 ≤ z) :
    a z < z ↔
      weight (a (z - 1)) ≤ ((Finset.Icc 1 (z - 1)).filter (fun u => u ∉ terms (z - 2))).card := by
  classical
  cases z with
  | zero => omega
  | succ z1 =>
    cases z1 with
    | zero => omega
    | succ k =>
      have ha_eq : a (k + 2) = Nat.nth (fun u => 0 < u ∧ u ∉ terms k) (weight (a (k + 1)) - 1) := by
        rw [a_succ_eq_next]
        unfold next
        have hhead : (terms k).headD 0 = a (k + 1) := by simp [a]
        rw [hhead]
      let p : ℕ → Prop := fun u => 0 < u ∧ u ∉ terms k
      have hp : {u : ℕ | p u}.Infinite := infinite_unused (terms k)
      have hw1 : 1 ≤ weight (a (k + 1)) := weight_pos _ (a_pos _ (by omega))
      have hcount_eq : Nat.count p (k + 2) =
          ((Finset.Icc 1 (k + 1)).filter (fun u => u ∉ terms k)).card := by
        rw [Nat.count_eq_card_filter_range]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, p]
        constructor
        · rintro ⟨hu1, hu0, hunot⟩
          exact ⟨⟨by omega, by omega⟩, hunot⟩
        · rintro ⟨⟨hu1, hu2⟩, hunot⟩
          exact ⟨by omega, by omega, hunot⟩
      have hiff : Nat.nth p (weight (a (k + 1)) - 1) < k + 2 ↔
          weight (a (k + 1)) - 1 < Nat.count p (k + 2) := by
        constructor
        · intro hlt
          have hle : Nat.count p (Nat.nth p (weight (a (k + 1)) - 1)) < Nat.count p (k + 2) := by
            have hmem : p (Nat.nth p (weight (a (k + 1)) - 1)) := Nat.nth_mem_of_infinite hp _
            have hsub : (Finset.range (Nat.nth p (weight (a (k + 1)) - 1))).filter p ⊂
                (Finset.range (k + 2)).filter p := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨Nat.nth p (weight (a (k + 1)) - 1), ?_, ?_⟩
                · simp [Finset.mem_filter, Finset.mem_range, hlt, hmem]
                · simp [Finset.mem_filter, Finset.mem_range]
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
                exact ⟨lt_trans hu.1 hlt, hu.2⟩
            rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
            exact Finset.card_lt_card hsub
          rwa [Nat.count_nth_of_infinite hp] at hle
        · intro hlt
          exact Nat.nth_lt_of_lt_count hlt
      change a (k + 2) < k + 2 ↔
        weight (a (k + 1)) ≤ ((Finset.Icc 1 (k + 1)).filter (fun u => u ∉ terms k)).card
      rw [ha_eq, ← hcount_eq]
      have h2 : weight (a (k + 1)) - 1 < Nat.count p (k + 2) ↔
          weight (a (k + 1)) ≤ Nat.count p (k + 2) := by omega
      exact hiff.trans h2

/-- Every strict descent vertex `z ≥ 2` (`a z < z`) has predecessor Hamming weight bounded by
`Nat.log 2 (z - 1)`. -/
theorem weight_pred_le_log_of_descent (z : ℕ) (hz : 2 ≤ z) (hlt : a z < z) :
    weight (a (z - 1)) ≤ Nat.log 2 (z - 1) := by
  have h1 := (a_lt_self_iff_weight_le_holes z hz).mp hlt
  have h2 := holes_card_eq_exit_card (z - 1) (by omega)
  have h3 := exit_card_le_log (z - 1)
  have hsub : z - 1 - 1 = z - 2 := by omega
  rw [hsub] at h2
  omega

private lemma a_small_vals : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 := by
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 2 := by
    let P0 : ℕ → Prop := fun m => 0 < m ∧ m ∉ terms 0
    have hcnt : Nat.count P0 2 = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm ⟨hm0, hmn⟩
      have hm2 : m < 2 := Finset.mem_range.mp hm
      have hm1 : m = 1 := by omega
      subst hm1
      exact hmn (by simp [terms])
    have hnth : Nat.nth P0 0 = 2 := by
      have h := Nat.nth_count (p := P0) (n := 2) ⟨by norm_num, by simp [terms]⟩
      rwa [hcnt] at h
    rw [show (2 : ℕ) = 0 + 2 by rfl, a_succ_eq_next]
    unfold next
    have hw : weight ((terms 0).headD 0) = 1 := by decide
    rw [hw]
    exact hnth
  have h3 : a 3 = 3 := by
    let P1 : ℕ → Prop := fun m => 0 < m ∧ m ∉ terms 1
    have hcnt : Nat.count P1 3 = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm ⟨hm0, hmn⟩
      have hm3 : m < 3 := Finset.mem_range.mp hm
      have h12 : m = 1 ∨ m = 2 := by omega
      rcases h12 with rfl | rfl
      · exact hmn ((terms_mem_iff 1 1).mpr ⟨1, le_rfl, by omega, h1⟩)
      · exact hmn ((terms_mem_iff 1 2).mpr ⟨2, by omega, by omega, h2⟩)
    have h3not : 3 ∉ terms 1 := by
      intro hmem
      obtain ⟨i, hi1, hi2, hia⟩ := (terms_mem_iff 1 3).mp hmem
      have h12 : i = 1 ∨ i = 2 := by omega
      rcases h12 with rfl | rfl <;> omega
    have hnth : Nat.nth P1 0 = 3 := by
      have h := Nat.nth_count (p := P1) (n := 3) ⟨by norm_num, h3not⟩
      rwa [hcnt] at h
    rw [show (3 : ℕ) = 1 + 2 by rfl, a_succ_eq_next]
    unfold next
    have hhead : (terms 1).headD 0 = a 2 := by simp [a]
    rw [hhead, h2]
    have hw : weight 2 = 1 := by decide
    rw [hw]
    exact hnth
  exact ⟨h1, h2, h3⟩

private lemma bounded_of_cycle {z L : ℕ} (hL : 1 ≤ L) (hcyc : a^[L] z = z) :
    ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M := by
  have hmul : ∀ q : ℕ, a^[L * q] z = z := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc]
  have hmod : ∀ k : ℕ, a^[k] z = a^[k % L] z := by
    intro k
    have hdiv : L * (k / L) + k % L = k := Nat.div_add_mod k L
    conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hmul]
  refine ⟨((Finset.range L).image (fun r => a^[r] z)).sup id, fun k => ?_⟩
  rw [hmod k]
  have hmem : a^[k % L] z ∈ (Finset.range L).image (fun r => a^[r] z) :=
    Finset.mem_image.mpr ⟨k % L, Finset.mem_range.mpr (Nat.mod_lt k (by omega)), rfl⟩
  exact Finset.le_sup (f := id) hmem

/-- Every unbounded forward orbit of `a` consists of pairwise distinct iterates. -/
theorem unbounded_orbit_inj {z : ℕ} (hz : 1 ≤ z) (hunb : ¬ ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M)
    {i j : ℕ} (h : a^[i] z = a^[j] z) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcyc : a^[j - i] z = z := by
      apply a_iter_inj i (a_iter_pos z hz (j - i)) hz
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact h.symm
    exact hunb (bounded_of_cycle (by omega) hcyc)
  · have hcyc : a^[i - j] z = z := by
      apply a_iter_inj j (a_iter_pos z hz (i - j)) hz
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]
      exact h
    exact hunb (bounded_of_cycle (by omega) hcyc)

/-- Every unbounded forward orbit of `a` diverges to `∞`. -/
theorem unbounded_orbit_diverges {z : ℕ} (hz : 1 ≤ z)
    (hunb : ¬ ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M) (B : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < a^[k] z := by
  classical
  let S : Set ℕ := {k : ℕ | a^[k] z ≤ B}
  have hfin : S.Finite := by
    have himg : ((fun k => a^[k] z) '' S) ⊆ Set.Iic B := by
      rintro y ⟨k, hk, rfl⟩
      exact hk
    have hfinImg : ((fun k => a^[k] z) '' S).Finite := (Set.finite_Iic B).subset himg
    exact Set.Finite.of_finite_image hfinImg (fun i _ j _ h => unbounded_orbit_inj hz hunb h)
  let F : Finset ℕ := hfin.toFinset
  refine ⟨F.sup id + 1, fun k hk => ?_⟩
  by_contra hle
  have hkS : k ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact not_lt.mp hle
  have hle_sup : k ≤ F.sup id := Finset.le_sup (f := id) hkS
  omega

/-- Every unbounded forward orbit starting in `[1, B]` has a last exit `x ∈ [1, B]` with
`B < a x ≤ B + Nat.log 2 B` whose forward orbit never returns to `[1, B]`. -/
theorem unbounded_orbit_last_exit {z B : ℕ} (hz : 1 ≤ z) (hzB : z ≤ B)
    (hunb : ¬ ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M) :
    ∃ k : ℕ, 1 ≤ a^[k] z ∧ a^[k] z ≤ B ∧ B < a (a^[k] z) ∧
      a (a^[k] z) ≤ B + Nat.log 2 B ∧ ∀ j : ℕ, 1 ≤ j → B < a^[j] (a^[k] z) := by
  classical
  obtain ⟨K, hK⟩ := unbounded_orbit_diverges hz hunb B
  let T : Finset ℕ := (Finset.range (K + 1)).filter (fun k => a^[k] z ≤ B)
  have h0 : 0 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos K, by simpa using hzB⟩
  let k : ℕ := T.max' ⟨0, h0⟩
  have hk_mem : k ∈ T := Finset.max'_mem T ⟨0, h0⟩
  have hk_le : a^[k] z ≤ B := (Finset.mem_filter.mp hk_mem).2
  have hk_pos : 1 ≤ a^[k] z := a_iter_pos z hz k
  have hstay : ∀ j : ℕ, 1 ≤ j → B < a^[j] (a^[k] z) := by
    intro j hj
    rw [← Function.iterate_add_apply]
    by_cases hlt : j + k < K + 1
    · by_contra hnot
      have hmem : j + k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, not_lt.mp hnot⟩
      have hle_max : j + k ≤ k := Finset.le_max' T (j + k) hmem
      omega
    · exact hK (j + k) (by omega)
  have hgt : B < a (a^[k] z) := by
    simpa using hstay 1 le_rfl
  have hdisp : a (a^[k] z) ≤ B + Nat.log 2 B := by
    have h1 := a_le_add_log (a^[k] z) hk_pos
    have h2 : Nat.log 2 (a^[k] z) ≤ Nat.log 2 B := Nat.log_mono_right hk_le
    omega
  exact ⟨k, hk_pos, hk_le, hgt, hdisp, hstay⟩

/-- Any unbounded forward orbit from a strict descent vertex `a z < z` visits a strict local
minimum `m ≥ 4` (with `m < a m ≤ m + Nat.log 2 m` and a descent preimage `p > m` satisfying the
exact hole-weight and cut-capacity bounds) that never returns to `[1, m]`. -/
theorem unbounded_descent_has_escaping_local_min {z : ℕ} (hz : 1 ≤ z) (hlt : a z < z)
    (hunb : ¬ ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M) :
    ∃ m p : ℕ, 4 ≤ m ∧ m < a m ∧ a m ≤ m + Nat.log 2 m ∧
      m < p ∧ a p = m ∧
      weight (a (p - 1)) ≤ ((Finset.Icc 1 (p - 1)).filter (fun u => u ∉ terms (p - 2))).card ∧
      weight (a (p - 1)) ≤ Nat.log 2 (p - 1) ∧
      ∀ k : ℕ, 1 ≤ k → m < a^[k] m := by
  classical
  have hex : ∃ y : ℕ, ∃ k : ℕ, a^[k] z = y := ⟨z, 0, rfl⟩
  set m : ℕ := Nat.find hex with hm_def
  obtain ⟨k₀, hk₀_raw⟩ := Nat.find_spec hex
  have hk₀ : a^[k₀] z = m := hk₀_raw
  have hm_min : ∀ k : ℕ, m ≤ a^[k] z := fun k => Nat.find_min' hex ⟨k, rfl⟩
  have hm_pos : 1 ≤ m := by
    rw [← hk₀]
    exact a_iter_pos z hz k₀
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hk0
    have hk0' : k₀ = 0 := by omega
    subst hk0'
    simp only [Function.iterate_zero, id_eq] at hk₀
    have h1 := hm_min 1
    simp only [Function.iterate_one] at h1
    omega
  let p : ℕ := a^[k₀ - 1] z
  have hap : a p = m := by
    change a (a^[k₀ - 1] z) = m
    rw [← Function.iterate_succ_apply' a (k₀ - 1) z, show (k₀ - 1).succ = k₀ by omega, hk₀]
  have hmp : m < p := by
    have hle : m ≤ p := hm_min (k₀ - 1)
    have hne : m ≠ p := by
      intro heq
      have hidx : k₀ = k₀ - 1 := unbounded_orbit_inj hz hunb (hk₀.trans heq)
      omega
    omega
  have hmam : m < a m := by
    have ham_eq : a m = a^[k₀ + 1] z := by
      rw [← hk₀, ← Function.iterate_succ_apply' a k₀ z]
    have hle : m ≤ a m := by
      rw [ham_eq]
      exact hm_min (k₀ + 1)
    have hne : m ≠ a m := by
      intro heq
      have hidx : k₀ = k₀ + 1 := unbounded_orbit_inj hz hunb (hk₀.trans (heq.trans ham_eq))
      omega
    omega
  have hm4 : 4 ≤ m := by
    obtain ⟨ha1, ha2, ha3⟩ := a_small_vals
    by_contra hlt4
    have h123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases h123 with hm1 | hm2 | hm3
    · rw [hm1, ha1] at hmam; omega
    · rw [hm2, ha2] at hmam; omega
    · rw [hm3, ha3] at hmam; omega
  have hdisp : a m ≤ m + Nat.log 2 m := a_le_add_log m hm_pos
  have hp2 : 2 ≤ p := by omega
  have hdesc_p : a p < p := by omega
  have hholes :
      weight (a (p - 1)) ≤ ((Finset.Icc 1 (p - 1)).filter (fun u => u ∉ terms (p - 2))).card :=
    (a_lt_self_iff_weight_le_holes p hp2).mp hdesc_p
  have hlog : weight (a (p - 1)) ≤ Nat.log 2 (p - 1) :=
    weight_pred_le_log_of_descent p hp2 hdesc_p
  have hesc : ∀ k : ℕ, 1 ≤ k → m < a^[k] m := by
    intro k hk
    have heq : a^[k] m = a^[k + k₀] z := by
      rw [← hk₀, ← Function.iterate_add_apply]
    have hle : m ≤ a^[k] m := by
      rw [heq]
      exact hm_min (k + k₀)
    have hne : m ≠ a^[k] m := by
      intro h
      have hidx : k₀ = k + k₀ := unbounded_orbit_inj hz hunb (hk₀.trans (h.trans heq))
      omega
    omega
  exact ⟨m, p, hm4, hmam, hdisp, hmp, hap, hholes, hlog, hesc⟩

/-- `OMA.R_oeis_a357961_R1_H2_R1.H2` is logically equivalent to the full finite-cycles conjecture
for OEIS A357961. -/
theorem H2_iff_full_conjecture :
    OMA.R_oeis_a357961_R1_H2_R1.H2 ↔ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ a^[k] n = n := by
  constructor
  · intro hh2 n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      obtain ⟨p, hp1, hpa⟩ := a_surj n hn1
      rcases lt_trichotomy p n with hplt | rfl | hpgt
      · obtain ⟨k, hk1, hk⟩ := ih p hplt hp1
        refine ⟨k, hk1, ?_⟩
        have hcomm : a^[k] n = a (a^[k] p) := by
          rw [← hpa, ← Function.iterate_succ_apply a k p, Function.iterate_succ_apply' a k p]
        rw [hcomm, hk, hpa]
      · exact ⟨1, le_rfl, by simpa using hpa⟩
      · have hdesc : a p < p := by omega
        obtain ⟨M, hM⟩ := hh2 p hp1 hdesc
        obtain ⟨k, hk1, hk⟩ := cycle_of_bounded_orbit hp1 hM
        refine ⟨k, hk1, ?_⟩
        have hcomm : a^[k] n = a (a^[k] p) := by
          rw [← hpa, ← Function.iterate_succ_apply a k p, Function.iterate_succ_apply' a k p]
        rw [hcomm, hk, hpa]
  · intro hfull z hz1 _
    obtain ⟨L, hL1, hLcyc⟩ := hfull z hz1
    exact bounded_of_cycle hL1 hLcyc

/-- Strict local minima `m ≥ 4` with a descent preimage `p > m` satisfying the exact hole-weight
and cut-capacity bounds and `Even (weight (a (p - 1)))` eventually return to `[1, m]`. -/
def H1 : Prop :=
  ∀ m p : ℕ, 4 ≤ m → m < a m → a m ≤ m + Nat.log 2 m →
    m < p → a p = m →
    weight (a (p - 1)) ≤ ((Finset.Icc 1 (p - 1)).filter (fun u => u ∉ terms (p - 2))).card →
    weight (a (p - 1)) ≤ Nat.log 2 (p - 1) →
    Even (weight (a (p - 1))) →
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] m ≤ m

/-- Strict local minima `m ≥ 4` with a descent preimage `p > m` satisfying the exact hole-weight
and cut-capacity bounds and `Odd (weight (a (p - 1)))` eventually return to `[1, m]`. -/
def H2 : Prop :=
  ∀ m p : ℕ, 4 ≤ m → m < a m → a m ≤ m + Nat.log 2 m →
    m < p → a p = m →
    weight (a (p - 1)) ≤ ((Finset.Icc 1 (p - 1)).filter (fun u => u ∉ terms (p - 2))).card →
    weight (a (p - 1)) ≤ Nat.log 2 (p - 1) →
    Odd (weight (a (p - 1))) →
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] m ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1_H2_R1.H2 := by
  intro h1 h2 z hz1 hlt
  by_contra hunb
  obtain ⟨m, p, hm4, hmam, hdisp, hmp, hap, hholes, hlog, hesc⟩ :=
    unbounded_descent_has_escaping_local_min hz1 hlt hunb
  have hret : ∃ k : ℕ, 1 ≤ k ∧ a^[k] m ≤ m := by
    rcases Nat.even_or_odd (weight (a (p - 1))) with he | ho
    · exact h1 m p hm4 hmam hdisp hmp hap hholes hlog he
    · exact h2 m p hm4 hmam hdisp hmp hap hholes hlog ho
  obtain ⟨k, hk1, hkle⟩ := hret
  exact absurd hkle (not_le_of_gt (hesc k hk1))

end OMA.R_oeis_a357961_R1_H2_R1_H2_R1
