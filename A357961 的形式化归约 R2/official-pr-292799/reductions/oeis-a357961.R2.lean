import OMAStatements.S_oeis_a357961
import Mathlib

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction oeis-a357961.R2: Bijectivity, cut-capacity bound, and strict local-minimum reduction

We prove unconditionally for OEIS A357961 (`a`):
1. Positivity (`a_pos`) and injectivity (`a_inj`) on positive integers `n ≥ 1`.
2. The binary Hamming-weight bound `2 ^ weight m ≤ m + 1` and the upper displacement bound
   `a n ≤ n + Nat.log 2 n` for all `n ≥ 1` (`a_le_add_log`).
3. **Surjectivity / Bijectivity (`a_surj`)**: `a` is a permutation of `{n : ℕ | 1 ≤ n}`.
   If any positive integer were omitted, the two smallest omitted values `s₁ < s₂` would eventually
   occupy the 1st and 2nd unused positions, preventing `weight (a n) = 2` for all `n > N₂`, which
   contradicts the `C(m, 2)` weight-2 integers in `[1, 2^m]` versus at most `m` holes allowed by
   `a_le_add_log`.
4. **Cut-capacity bound (`exit_card_le_log`)**: For every `B ≥ 1`, at most `Nat.log 2 B` indices
   `x ∈ [1, B]` map above `B`.
5. **Strict local-minimum reduction**: Using strong induction on `n` together with bijectivity
   (`a_surj` and `a_inj`), any `n ≥ 1` with `a n ≤ n` or `a⁻¹ n < n` is immediately reduced to a
   strictly smaller index. Only **strict local minima** (`4 ≤ n`, `n < a n ≤ n + Nat.log 2 n`, and
   a preimage `p > n` with `a p = n`) remain, and returning to `[1, n]` suffices to close their cycles.

We split the remaining strict local minima evenly by the parity of `weight n`:
* `H1`: Strict local minima with `Even (weight n)` eventually return to `[1, n]`.
* `H2`: Strict local minima with `Odd (weight n)` eventually return to `[1, n]`.
-/

namespace OMA.R_oeis_a357961_R2

open OMA.S_oeis_a357961

private lemma infinite_unused (l : List ℕ) : {m : ℕ | 0 < m ∧ m ∉ l}.Infinite := by
  have h1 : (Set.Ioi (0 : ℕ)).Infinite := Set.Ioi_infinite 0
  have h2 : ({m : ℕ | m ∈ l} : Set ℕ).Finite := l.finite_toSet
  have hEq : {m : ℕ | 0 < m ∧ m ∉ l} = Set.Ioi (0 : ℕ) \ {m : ℕ | m ∈ l} := by
    ext m
    simp [Set.mem_Ioi]
  rw [hEq]
  exact h1.sdiff h2

private lemma next_spec (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  unfold next
  exact Nat.nth_mem_of_infinite (infinite_unused l) _

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma a_one : a 1 = 1 := rfl

private lemma a_succ_eq_next (k : ℕ) : a (k + 2) = next (terms k) := by
  simp [a, terms]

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

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [a_one]
    | succ j =>
      rw [a_succ_eq_next]
      exact (next_spec (terms j)).1

private lemma a_inj_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j' =>
    cases j' with
    | zero => omega
    | succ k =>
      rw [a_succ_eq_next]
      have hmem : a i ∈ terms k := (terms_mem_iff k (a i)).mpr ⟨i, hi, by omega, rfl⟩
      intro heq
      rw [heq] at hmem
      exact (next_spec (terms k)).2 hmem

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (a_inj_lt hi hlt)
  · exact heq
  · exact absurd h.symm (a_inj_lt hj hgt)

private lemma a_iter_pos (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : 1 ≤ a^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_pos _ ih

private lemma a_iter_inj (k : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : a^[k] i = a^[k] j) : i = j := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (a_inj (a_iter_pos i hi k) (a_iter_pos j hj k) h)

private lemma nth_unused_le (l : List ℕ) (r : ℕ) :
    Nat.nth (fun m => 0 < m ∧ m ∉ l) r ≤ l.length + r + 1 := by
  classical
  by_contra hgt
  have hgt' : l.length + r + 1 < Nat.nth (fun m => 0 < m ∧ m ∉ l) r := Nat.lt_of_not_ge hgt
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  have hp : {m : ℕ | p m}.Infinite := infinite_unused l
  let I : Finset ℕ := Finset.Icc 1 (l.length + r + 1)
  let S : Finset ℕ := I.filter (fun m => m ∉ l)
  let T : Finset ℕ := I.filter (fun m => m ∈ l)
  have hpart : S.card + T.card = I.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext m
      simp only [S, T, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro m h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hI : I.card = l.length + r + 1 := by simp [I]
  have hT : T.card ≤ l.length := by
    have hsub : T ⊆ l.toFinset := by
      intro m hm
      simp only [T, Finset.mem_filter, List.mem_toFinset] at hm ⊢
      exact hm.2
    exact (Finset.card_le_card hsub).trans l.toFinset_card_le
  have hS : r + 1 ≤ S.card := by omega
  have hsubR : S ⊆ (Finset.range (Nat.nth p r)).filter p := by
    intro m hm
    simp only [S, I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, p] at hm ⊢
    exact ⟨by omega, ⟨by omega, hm.2⟩⟩
  have hcnt : ((Finset.range (Nat.nth p r)).filter p).card = r := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hp r
  have hle : S.card ≤ r := (Finset.card_le_card hsubR).trans_eq hcnt
  omega

private lemma weight_pow_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [weight]
    · have hdig : Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) :=
        Nat.digits_def' (by norm_num) hm
      have hw : weight m = m % 2 + weight (m / 2) := by
        unfold weight
        rw [hdig, List.sum_cons]
      have ih' : 2 ^ weight (m / 2) ≤ m / 2 + 1 := ih (m / 2) (Nat.div_lt_self hm (by norm_num))
      rw [hw, pow_add]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega

private lemma weight_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm0 : 0 < m := by omega
    have hdig : Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) :=
      Nat.digits_def' (by norm_num) hm0
    have hw : weight m = m % 2 + weight (m / 2) := by
      unfold weight
      rw [hdig, List.sum_cons]
    rw [hw]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have ih' := ih (m / 2) (Nat.div_lt_self hm0 (by norm_num)) (by omega)
      omega
    · omega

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

private lemma a_succ_le (n : ℕ) (hn : 1 ≤ n) : a (n + 1) ≤ n + weight (a n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [a_succ_eq_next]
    unfold next
    have hhead : (terms k).headD 0 = a (k + 1) := by simp [a]
    rw [hhead]
    have hle := nth_unused_le (terms k) (weight (a (k + 1)) - 1)
    rw [terms_length] at hle
    have hw : 1 ≤ weight (a (k + 1)) := weight_pos _ (a_pos _ (by omega))
    omega

lemma a_le_add_log (n : ℕ) (hn : 1 ≤ n) : a n ≤ n + Nat.log 2 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [a_one]
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih : a (k + 1) ≤ k + 1 + Nat.log 2 (k + 1) := ih hk
      have hlog_le : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
      have ha_bound : a (k + 1) + 1 ≤ 2 * (k + 1) + 1 := by omega
      have hpow : k + 2 < 2 ^ (Nat.log 2 (k + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (k + 2)
      have hpow2 : 2 * (k + 1) + 1 < 2 ^ (Nat.log 2 (k + 2) + 2) := by
        have : 2 ^ (Nat.log 2 (k + 2) + 2) = 2 * 2 ^ (Nat.log 2 (k + 2) + 1) := by rw [pow_succ']
        omega
      have hwpow : 2 ^ weight (a (k + 1)) < 2 ^ (Nat.log 2 (k + 2) + 2) :=
        lt_of_le_of_lt ((weight_pow_le _).trans ha_bound) hpow2
      have hw_lt : weight (a (k + 1)) < Nat.log 2 (k + 2) + 2 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hwpow
      have hstep := a_succ_le (k + 1) hk
      have hlog_eq : Nat.log 2 (k + 1 + 1) = Nat.log 2 (k + 2) := rfl
      omega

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
    have := Nat.find_min hex hxs
    exact this ⟨hx1, fun n hn h => hxnot ⟨n, hn, h⟩⟩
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
        have hmem : m ∈ terms N₂' := hN₂' m (Finset.mem_erase.mpr ⟨hne, Finset.mem_Ico.mpr ⟨by omega, hms⟩⟩)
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
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl)).trans hmiss_le
  have hW₂_ub : W₂.card ≤ N₂ + m := by
    have hsplit : (W₂ \ Im).card + (W₂ ∩ Im).card = W₂.card :=
      Finset.card_sdiff_add_card_inter W₂ Im
    omega
  have hW₂_lb : m * (m - 1) / 2 ≤ W₂.card := card_weight_two_ge m
  have hquad : N₂ + m < m * (m - 1) / 2 := quad_gt N₂
  omega

/-- At most `Nat.log 2 B` indices in `[1, B]` map above `B`. -/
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

/-- Strict local minima of `a` with even Hamming weight eventually return to `[1, n]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even (weight n) →
    n < a n → a n ≤ n + Nat.log 2 n →
    (∃ p : ℕ, n < p ∧ a p = n) →
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] n ≤ n

/-- Strict local minima of `a` with odd Hamming weight eventually return to `[1, n]`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Odd (weight n) →
    n < a n → a n ≤ n + Nat.log 2 n →
    (∃ p : ℕ, n < p ∧ a p = n) →
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] n ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357961.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases le_or_gt (a n) n with hale | hagt
    · rcases eq_or_lt_of_le hale with heq | hlt
      · exact ⟨1, le_rfl, by simpa using heq⟩
      · obtain ⟨k, hk1, hk⟩ := ih (a n) hlt (a_pos n hn1)
        refine ⟨k, hk1, ?_⟩
        apply a_inj (a_iter_pos n hn1 k) hn1
        have hcomm : a (a^[k] n) = a^[k] (a n) := by
          rw [← Function.iterate_succ_apply' a k n, Function.iterate_succ_apply a k n]
        rw [hcomm, hk]
    · obtain ⟨p, hp1, hpa⟩ := a_surj n hn1
      rcases lt_or_ge p n with hplt | hpge
      · obtain ⟨k, hk1, hk⟩ := ih p hplt hp1
        refine ⟨k, hk1, ?_⟩
        have hcomm : a^[k] n = a (a^[k] p) := by
          rw [← hpa, ← Function.iterate_succ_apply a k p, Function.iterate_succ_apply' a k p]
        rw [hcomm, hk, hpa]
      · have hpgt : n < p := by
          rcases eq_or_lt_of_le hpge with rfl | hgt
          · omega
          · exact hgt
        have hn4 : 4 ≤ n := by
          obtain ⟨ha1, ha2, ha3⟩ := a_small_vals
          by_contra hlt4
          have h123 : n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases h123 with rfl | rfl | rfl <;> omega
        have hdisp : a n ≤ n + Nat.log 2 n := a_le_add_log n hn1
        have hret : ∃ k : ℕ, 1 ≤ k ∧ a^[k] n ≤ n := by
          rcases Nat.even_or_odd (weight n) with hwe | hwo
          · exact h1 n hn4 hwe hagt hdisp ⟨p, hpgt, hpa⟩
          · exact h2 n hn4 hwo hagt hdisp ⟨p, hpgt, hpa⟩
        obtain ⟨k, hk1, hkle⟩ := hret
        rcases eq_or_lt_of_le hkle with heq | hlt
        · exact ⟨k, hk1, heq⟩
        · obtain ⟨L, hL1, hL⟩ := ih (a^[k] n) hlt (a_iter_pos n hn1 k)
          refine ⟨L, hL1, ?_⟩
          apply a_iter_inj k (a_iter_pos n hn1 L) hn1
          have hcomm : a^[k] (a^[L] n) = a^[L] (a^[k] n) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
          rw [hcomm, hL]

end OMA.R_oeis_a357961_R2
