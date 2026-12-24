import OMAReductions.R_oeis_a357961_R1_H2_R1
import Mathlib

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction oeis-a357961.R1.H2.R1.H1.R1: Full bijection and exact hole-weight descent criterion

We prove unconditionally for OEIS A357961 (`a`):
1. **Full Surjectivity / Bijection** (`a_surj`): every positive integer `m ≥ 1` appears in the
   sequence `a`, proved via `a_le_add_log`, `a_inj`, and a weight-2 counting contradiction.
2. **Exact Non-Increasing Step Characterization** (`a_le_self_iff_weight_le_preholes`): for every
   `z ≥ 2`, `a z ≤ z` holds if and only if `weight (a (z - 1))` is at most the number of unused
   integers in `[1, z]` immediately before step `z`.
3. **Unconditional Pre-Hole Lower Bound & Power-of-2 Descent** (`one_le_preholes`,
   `a_le_self_of_weight_eq_one`): there is always at least one unused integer in `[1, z]` before
   step `z ≥ 2`, so any index preceded by a power of 2 satisfies `a z ≤ z`.

Using `a_le_self_iff_weight_le_preholes`, we reduce `OMA.R_oeis_a357961_R1_H2_R1.H1` (no forever
strictly increasing orbit starting in `(2^m, 2^m + m]` for `m ≥ 7`) to the combinatorial
weight-versus-pre-hole crossing inequality on the two disjoint classes of window elements:
* `H1`: escaping-edge targets `y ∈ (2^m, 2^m + m]` with preimage in `[1, 2^m]`.
* `H2`: non-escaping window elements `y ∈ (2^m, 2^m + m]` whose preimage lies above `2^m`.
-/

namespace OMA.R_oeis_a357961_R1_H2_R1_H1_R1

open OMA.S_oeis_a357961
open OMA.R_oeis_a357961_R1_H2_R1

/-- Every escaping-edge target `y ∈ (2^m, 2^m + m]` (`m ≥ 7`, `y = a x` for some `x ∈ [1, 2^m]`)
eventually hits an iterate whose predecessor Hamming weight is at most its pre-hole count. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∀ y : ℕ, 2 ^ m < y → y ≤ 2 ^ m + m →
    (∃ x : ℕ, 1 ≤ x ∧ x ≤ 2 ^ m ∧ a x = y) →
    ∃ k : ℕ, weight (a (a^[k] y - 1)) ≤
      ((Finset.Icc 1 (a^[k] y)).filter (fun u => u ∉ terms (a^[k] y - 2))).card

/-- Every non-escaping window element `y ∈ (2^m, 2^m + m]` (`m ≥ 7`, no preimage in `[1, 2^m]`)
eventually hits an iterate whose predecessor Hamming weight is at most its pre-hole count. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∀ y : ℕ, 2 ^ m < y → y ≤ 2 ^ m + m →
    (∀ x : ℕ, 1 ≤ x → x ≤ 2 ^ m → a x ≠ y) →
    ∃ k : ℕ, weight (a (a^[k] y - 1)) ≤
      ((Finset.Icc 1 (a^[k] y)).filter (fun u => u ∉ terms (a^[k] y - 2))).card

lemma mem_terms_iff (k m : ℕ) : m ∈ terms k ↔ ∃ i : ℕ, i ≤ k ∧ m = a (i + 1) := by
  induction k with
  | zero =>
    constructor
    · intro hm
      have hm1 : m = 1 := by simpa [terms] using hm
      exact ⟨0, le_rfl, hm1⟩
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simp [a, terms]
  | succ k ih =>
    constructor
    · intro hm
      simp only [terms, List.mem_cons] at hm
      rcases hm with rfl | hmem
      · exact ⟨k + 1, le_rfl, (a_succ_eq_next k).symm⟩
      · obtain ⟨i, hi, rfl⟩ := ih.mp hmem
        exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact a_mem_terms (k + 1) i hi

lemma mem_terms_mono {k1 k2 m : ℕ} (hk : k1 ≤ k2) (hm : m ∈ terms k1) : m ∈ terms k2 := by
  obtain ⟨i, hi, rfl⟩ := (mem_terms_iff k1 m).mp hm
  exact a_mem_terms k2 i (le_trans hi hk)

lemma exists_terms_cover (S : Finset ℕ) (hS : ∀ u ∈ S, ∃ n : ℕ, 1 ≤ n ∧ a n = u) :
    ∃ N : ℕ, ∀ u ∈ S, u ∈ terms N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hxs ih =>
    have hs : ∀ u ∈ s, ∃ n : ℕ, 1 ≤ n ∧ a n = u :=
      fun u hu => hS u (Finset.mem_insert_of_mem hu)
    obtain ⟨Ns, hNs⟩ := ih hs
    obtain ⟨nx, hnx1, hnx⟩ := hS x (Finset.mem_insert_self x s)
    refine ⟨max (nx - 1) Ns, ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hus
    · have hxmem : a nx ∈ terms (nx - 1) := by
        have h := a_mem_terms (nx - 1) (nx - 1) le_rfl
        rwa [Nat.sub_add_cancel hnx1] at h
      rw [← hnx]
      exact mem_terms_mono (le_max_left _ _) hxmem
    · exact mem_terms_mono (le_max_right _ _) (hNs u hus)

lemma weight_two_pow (k : ℕ) : weight (2 ^ k) = 1 := by
  induction k with
  | zero =>
    simp [weight]
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    have hdig : Nat.digits 2 (2 ^ (k + 1)) = (2 ^ (k + 1)) % 2 :: Nat.digits 2 ((2 ^ (k + 1)) / 2) :=
      Nat.digits_def' (by norm_num) hpos
    have hmod : (2 ^ (k + 1)) % 2 = 0 := by
      rw [pow_succ]
      omega
    have hdiv : (2 ^ (k + 1)) / 2 = 2 ^ k := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    unfold weight
    rw [hdig, List.sum_cons, hmod, hdiv, zero_add]
    exact ih

lemma weight_two_pow_add (i j : ℕ) (hij : i < j) : weight (2 ^ i + 2 ^ j) = 2 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j' =>
      have hpos : 0 < 2 ^ 0 + 2 ^ (j' + 1) := by positivity
      have hdig : Nat.digits 2 (2 ^ 0 + 2 ^ (j' + 1)) =
          (2 ^ 0 + 2 ^ (j' + 1)) % 2 :: Nat.digits 2 ((2 ^ 0 + 2 ^ (j' + 1)) / 2) :=
        Nat.digits_def' (by norm_num) hpos
      have hmod : (2 ^ 0 + 2 ^ (j' + 1)) % 2 = 1 := by
        rw [pow_zero, pow_succ]
        omega
      have hdiv : (2 ^ 0 + 2 ^ (j' + 1)) / 2 = 2 ^ j' := by
        rw [pow_zero, pow_succ]
        omega
      unfold weight
      rw [hdig, List.sum_cons, hmod, hdiv]
      change 1 + weight (2 ^ j') = 2
      rw [weight_two_pow]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j' =>
      have hij' : i < j' := by omega
      have hpos : 0 < 2 ^ (i + 1) + 2 ^ (j' + 1) := by positivity
      have hdig : Nat.digits 2 (2 ^ (i + 1) + 2 ^ (j' + 1)) =
          (2 ^ (i + 1) + 2 ^ (j' + 1)) % 2 :: Nat.digits 2 ((2 ^ (i + 1) + 2 ^ (j' + 1)) / 2) :=
        Nat.digits_def' (by norm_num) hpos
      have hmod : (2 ^ (i + 1) + 2 ^ (j' + 1)) % 2 = 0 := by
        rw [pow_succ, pow_succ]
        omega
      have hdiv : (2 ^ (i + 1) + 2 ^ (j' + 1)) / 2 = 2 ^ i + 2 ^ j' := by
        rw [pow_succ, pow_succ]
        omega
      unfold weight
      rw [hdig, List.sum_cons, hmod, hdiv, zero_add]
      exact ih j' hij'

lemma two_pow_add_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : 2 ^ i1 + 2 ^ j1 = 2 ^ i2 + 2 ^ j2) : i1 = i2 ∧ j1 = j2 := by
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · exfalso
      have hi1 : 2 ^ i1 < 2 ^ j1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr h1
      have hj12 : 2 ^ (j1 + 1) ≤ 2 ^ j2 :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      have h2j : 2 ^ (j1 + 1) = 2 ^ j1 + 2 ^ j1 := by rw [pow_succ]; omega
      have hle2 : 2 ^ j2 ≤ 2 ^ i2 + 2 ^ j2 := Nat.le_add_left _ _
      linarith
    · rfl
    · exfalso
      have hi2 : 2 ^ i2 < 2 ^ j2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr h2
      have hj21 : 2 ^ (j2 + 1) ≤ 2 ^ j1 :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      have h2j : 2 ^ (j2 + 1) = 2 ^ j2 + 2 ^ j2 := by rw [pow_succ]; omega
      have hle1 : 2 ^ j1 ≤ 2 ^ i1 + 2 ^ j1 := Nat.le_add_left _ _
      linarith
  subst hj
  have hi : 2 ^ i1 = 2 ^ i2 := by omega
  exact ⟨(Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hi, rfl⟩

lemma a_surj (m : ℕ) (hm : 1 ≤ m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  by_contra hnot
  have hex1 : ∃ x : ℕ, 1 ≤ x ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ x :=
    ⟨m, hm, fun n hn h => hnot ⟨n, hn, h⟩⟩
  let m1 : ℕ := Nat.find hex1
  have hm1_spec : 1 ≤ m1 ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ m1 := Nat.find_spec hex1
  have hm1_min : ∀ u : ℕ, 1 ≤ u → u < m1 → ∃ n : ℕ, 1 ≤ n ∧ a n = u := by
    intro u hu1 hult
    by_contra hnu
    have hcontra := Nat.find_min hex1 hult
    exact hcontra ⟨hu1, fun n hn h => hnu ⟨n, hn, h⟩⟩
  obtain ⟨N1, hN1⟩ := exists_terms_cover (Finset.Icc 1 (m1 - 1)) (by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    exact hm1_min u hu.1 (by omega))
  have hno_w1 : ∀ n : ℕ, N1 + 1 ≤ n → weight (a n) ≠ 1 := by
    intro n hn hw1
    have hmem_m1 : m1 ∉ terms (n - 1) := by
      intro hm1_in
      obtain ⟨i, _, hi⟩ := (mem_terms_iff (n - 1) m1).mp hm1_in
      exact hm1_spec.2 (i + 1) (by omega) hi.symm
    let p : ℕ → Prop := fun u => 0 < u ∧ u ∉ terms (n - 1)
    have hpm1 : p m1 := ⟨by omega, hmem_m1⟩
    have hcnt0 : Nat.count p m1 = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      simp only [Finset.mem_range] at hu
      intro hpu
      have hu_cov : u ∈ terms N1 := hN1 u (Finset.mem_Icc.mpr ⟨hpu.1, by omega⟩)
      exact hpu.2 (mem_terms_mono (by omega : N1 ≤ n - 1) hu_cov)
    have hnth0 : Nat.nth p 0 = m1 := by
      rw [← hcnt0]
      exact Nat.nth_count hpm1
    have han1 : a (n + 1) = m1 := by
      cases n with
      | zero => omega
      | succ k =>
        rw [a_succ_eq_next]
        unfold next
        have hhead : (terms k).headD 0 = a (k + 1) := by simp [a]
        rw [hhead, hw1]
        simpa [p] using hnth0
    exact hm1_spec.2 (n + 1) (by omega) han1
  let M1 : ℕ := ((Finset.Icc 1 (N1 + 1)).image a).sup id
  have hM1 : ∀ i : ℕ, 1 ≤ i → i ≤ N1 + 1 → a i ≤ M1 := by
    intro i hi1 hi2
    have hmem : a i ∈ (Finset.Icc 1 (N1 + 1)).image a :=
      Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
    exact Finset.le_sup (f := id) hmem
  let r1 : ℕ := max M1 m1 + 1
  have hr1_gt : max M1 m1 < 2 ^ r1 :=
    lt_trans (Nat.lt_succ_self (max M1 m1)) (Nat.lt_two_pow_self (n := r1))
  have hex2 : ∃ x : ℕ, m1 < x ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ x := by
    refine ⟨2 ^ r1, by omega, ?_⟩
    intro n hn hEq
    rcases le_or_gt n (N1 + 1) with hle | hgt
    · have := hM1 n hn hle
      omega
    · have hw := hno_w1 n (by omega)
      rw [hEq, weight_two_pow] at hw
      exact hw rfl
  let m2 : ℕ := Nat.find hex2
  have hm2_spec : m1 < m2 ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ m2 := Nat.find_spec hex2
  have hm2_min : ∀ u : ℕ, 1 ≤ u → u < m2 → u ≠ m1 → ∃ n : ℕ, 1 ≤ n ∧ a n = u := by
    intro u hu1 hult hune
    rcases lt_or_gt_of_ne hune with hlt1 | hgt1
    · exact hm1_min u hu1 hlt1
    · by_contra hnu
      have hcontra := Nat.find_min hex2 hult
      exact hcontra ⟨hgt1, fun n hn h => hnu ⟨n, hn, h⟩⟩
  obtain ⟨N2, hN2⟩ := exists_terms_cover ((Finset.Icc 1 (m2 - 1)).erase m1) (by
    intro u hu
    simp only [Finset.mem_erase, Finset.mem_Icc] at hu
    exact hm2_min u hu.2.1 (by omega) hu.1)
  have hno_w2 : ∀ n : ℕ, N2 + 1 ≤ n → weight (a n) ≠ 2 := by
    intro n hn hw2
    have hmem_m1 : m1 ∉ terms (n - 1) := by
      intro hm1_in
      obtain ⟨i, _, hi⟩ := (mem_terms_iff (n - 1) m1).mp hm1_in
      exact hm1_spec.2 (i + 1) (by omega) hi.symm
    have hmem_m2 : m2 ∉ terms (n - 1) := by
      intro hm2_in
      obtain ⟨i, _, hi⟩ := (mem_terms_iff (n - 1) m2).mp hm2_in
      exact hm2_spec.2 (i + 1) (by omega) hi.symm
    let p : ℕ → Prop := fun u => 0 < u ∧ u ∉ terms (n - 1)
    have hpm2 : p m2 := ⟨by omega, hmem_m2⟩
    have hfilt : (Finset.range m2).filter p = {m1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, p]
      constructor
      · rintro ⟨hum2, hu0, hunot⟩
        by_contra hne
        have hu_mem : u ∈ (Finset.Icc 1 (m2 - 1)).erase m1 := by
          simp only [Finset.mem_erase, Finset.mem_Icc]
          exact ⟨hne, by omega, by omega⟩
        exact hunot (mem_terms_mono (by omega : N2 ≤ n - 1) (hN2 u hu_mem))
      · rintro rfl
        exact ⟨hm2_spec.1, by omega, hmem_m1⟩
    have hcnt1 : Nat.count p m2 = 1 := by
      rw [Nat.count_eq_card_filter_range, hfilt, Finset.card_singleton]
    have hnth1 : Nat.nth p 1 = m2 := by
      rw [← hcnt1]
      exact Nat.nth_count hpm2
    have han1 : a (n + 1) = m2 := by
      cases n with
      | zero => omega
      | succ k =>
        rw [a_succ_eq_next]
        unfold next
        have hhead : (terms k).headD 0 = a (k + 1) := by simp [a]
        rw [hhead, hw2]
        simpa [p] using hnth1
    exact hm2_spec.2 (n + 1) (by omega) han1
  let M2 : ℕ := ((Finset.Icc 1 (N2 + 1)).image a).sup id
  have hM2 : ∀ i : ℕ, 1 ≤ i → i ≤ N2 + 1 → a i ≤ M2 := by
    intro i hi1 hi2
    have hmem : a i ∈ (Finset.Icc 1 (N2 + 1)).image a :=
      Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
    exact Finset.le_sup (f := id) hmem
  let L0 : ℕ := M2 + 1
  let L : ℕ := 2 * L0 + 5
  let P : Finset (ℕ × ℕ) := ((Finset.Ico L0 L) ×ˢ (Finset.Ico L0 L)).filter (fun q => q.1 < q.2)
  let W2 : Finset ℕ := P.image (fun q => 2 ^ q.1 + 2 ^ q.2)
  have hW2_card : W2.card = P.card := by
    apply Finset.card_image_of_injOn
    intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_coe, P, Finset.mem_filter] at hq1 hq2
    obtain ⟨hi, hj⟩ := two_pow_add_inj hq1.2 hq2.2 heq
    exact Prod.ext hi hj
  have hP_card : L < P.card := by
    let Q : Finset (ℕ × ℕ) := ((Finset.Ico L0 L) ×ˢ (Finset.Ico L0 L)).filter (fun q => q.2 < q.1)
    let D : Finset (ℕ × ℕ) := ((Finset.Ico L0 L) ×ˢ (Finset.Ico L0 L)).filter (fun q => q.1 = q.2)
    have hPQ : Q.card = P.card := by
      have hswap : Q = P.image Prod.swap := by
        ext ⟨x, y⟩
        simp only [Q, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, hyx⟩
          exact ⟨y, x, ⟨⟨hy, hx⟩, hyx⟩, rfl, rfl⟩
        · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl, rfl⟩
          exact ⟨⟨hv, hu⟩, huv⟩
      rw [hswap]
      exact Finset.card_image_of_injective P Prod.swap_injective
    have hD_card : D.card = L - L0 := by
      have hdiag : D = (Finset.Ico L0 L).image (fun x => (x, x)) := by
        ext ⟨x, y⟩
        simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, _⟩, rfl⟩
          exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨u, hu, rfl, rfl⟩
          exact ⟨⟨hu, hu⟩, rfl⟩
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ico]
    have hdisj1 : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [P, Q, Finset.mem_filter] at h1 h2
      omega
    have hdisj2 : Disjoint (P ∪ Q) D := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_union, P, Q, D, Finset.mem_filter] at h1 h2
      omega
    have hunion : (P ∪ Q) ∪ D = (Finset.Ico L0 L) ×ˢ (Finset.Ico L0 L) := by
      ext q
      simp only [Finset.mem_union, P, Q, D, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy q.1 q.2 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inr ⟨h, h3⟩)
    have htot : P.card + Q.card + D.card = (L - L0) * (L - L0) := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
        Finset.card_product, Nat.card_Ico]
    rw [hPQ, hD_card] at htot
    have hLL0 : L - L0 = L0 + 5 := by omega
    have hLdef : L = 2 * L0 + 5 := rfl
    rw [hLL0] at htot
    nlinarith
  let A : Finset ℕ := (Finset.Icc 1 (2 ^ L)).image a
  have hA_card : A.card = 2 ^ L := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      exact a_inj hi.1 hj.1 heq
  have hA_sub : A ⊆ Finset.Icc 1 (2 ^ L + L) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_Icc] at hi ⊢
    refine ⟨a_pos i hi.1, ?_⟩
    have hdisp := a_le_add_log i hi.1
    have hlog : Nat.log 2 i ≤ L := by
      calc Nat.log 2 i ≤ Nat.log 2 (2 ^ L) := Nat.log_mono_right hi.2
        _ = L := Nat.log_pow (by norm_num) L
    omega
  have hW2_sub : W2 ⊆ Finset.Icc 1 (2 ^ L + L) := by
    intro w hw
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hw
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hij
    simp only [Finset.mem_Icc]
    have h1 : 1 ≤ 2 ^ i + 2 ^ j :=
      le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
    have h2 : 2 ^ i + 2 ^ j ≤ 2 ^ L := by
      have hi_lt : 2 ^ i < 2 ^ j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hij.2
      have hj_le : 2 ^ (j + 1) ≤ 2 ^ L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hij.1.2.2)
      have h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
      linarith
    exact ⟨h1, le_trans h2 (Nat.le_add_right _ _)⟩
  have hdisj : Disjoint A W2 := by
    rw [Finset.disjoint_left]
    intro w hwA hwW
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hwA
    simp only [Finset.mem_Icc] at hn
    obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hwW
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hij
    rcases le_or_gt n (N2 + 1) with hle | hgt
    · have haM2 := hM2 n hn.1 hle
      have hM2_lt : M2 < 2 ^ L0 :=
        lt_trans (Nat.lt_succ_self M2) (Nat.lt_two_pow_self (n := L0))
      have hL0_le : 2 ^ L0 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hij.1.1.1
      have hlt_an : a n < 2 ^ i + 2 ^ j := by
        calc a n ≤ M2 := haM2
          _ < 2 ^ L0 := hM2_lt
          _ ≤ 2 ^ i := hL0_le
          _ ≤ 2 ^ i + 2 ^ j := Nat.le_add_right _ _
      exact absurd heq (ne_of_gt hlt_an)
    · have hne2 := hno_w2 n (by omega)
      rw [← heq, weight_two_pow_add i j hij.2] at hne2
      exact hne2 rfl
  have hcard_le : (A ∪ W2).card ≤ (Finset.Icc 1 (2 ^ L + L)).card :=
    Finset.card_le_card (Finset.union_subset hA_sub hW2_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hW2_card] at hcard_le
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
  omega

lemma a_le_self_iff_weight_le_preholes (z : ℕ) (hz : 2 ≤ z) :
    a z ≤ z ↔
      weight (a (z - 1)) ≤ ((Finset.Icc 1 z).filter (fun u => u ∉ terms (z - 2))).card := by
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
      have hcount_eq : Nat.count p (k + 3) =
          ((Finset.Icc 1 (k + 2)).filter (fun u => u ∉ terms k)).card := by
        rw [Nat.count_eq_card_filter_range]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, p]
        constructor
        · rintro ⟨hu1, hu0, hunot⟩
          exact ⟨⟨by omega, by omega⟩, hunot⟩
        · rintro ⟨⟨hu1, hu2⟩, hunot⟩
          exact ⟨by omega, by omega, hunot⟩
      have hiff : Nat.nth p (weight (a (k + 1)) - 1) < k + 3 ↔
          weight (a (k + 1)) - 1 < Nat.count p (k + 3) := by
        constructor
        · intro hlt
          have hle : Nat.count p (Nat.nth p (weight (a (k + 1)) - 1)) < Nat.count p (k + 3) := by
            have hmem : p (Nat.nth p (weight (a (k + 1)) - 1)) := Nat.nth_mem_of_infinite hp _
            have hsub : (Finset.range (Nat.nth p (weight (a (k + 1)) - 1))).filter p ⊂
                (Finset.range (k + 3)).filter p := by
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
      change a (k + 2) ≤ k + 2 ↔
        weight (a (k + 1)) ≤ ((Finset.Icc 1 (k + 2)).filter (fun u => u ∉ terms k)).card
      rw [ha_eq, ← hcount_eq]
      have h1 : Nat.nth p (weight (a (k + 1)) - 1) ≤ k + 2 ↔
          Nat.nth p (weight (a (k + 1)) - 1) < k + 3 := by omega
      have h2 : weight (a (k + 1)) - 1 < Nat.count p (k + 3) ↔
          weight (a (k + 1)) ≤ Nat.count p (k + 3) := by omega
      exact h1.trans (hiff.trans h2)

lemma one_le_preholes (z : ℕ) (hz : 2 ≤ z) :
    1 ≤ ((Finset.Icc 1 z).filter (fun u => u ∉ terms (z - 2))).card := by
  classical
  let I : Finset ℕ := Finset.Icc 1 z
  let S : Finset ℕ := I.filter (fun u => u ∉ terms (z - 2))
  let T : Finset ℕ := I.filter (fun u => u ∈ terms (z - 2))
  have hpart : S.card + T.card = I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun u => u ∈ terms (z - 2))
    simpa [S, T, add_comm] using h
  have hI : I.card = z := by simp [I]
  have hT : T.card ≤ (terms (z - 2)).length := by
    have hsub : T ⊆ (terms (z - 2)).toFinset := by
      intro u hu
      simp only [T, Finset.mem_filter, List.mem_toFinset] at hu ⊢
      exact hu.2
    exact (Finset.card_le_card hsub).trans (terms (z - 2)).toFinset_card_le
  have hlen : (terms (z - 2)).length = z - 1 := by
    rw [terms_length]
    omega
  change 1 ≤ S.card
  omega

lemma a_le_self_of_weight_eq_one (z : ℕ) (hz : 2 ≤ z) (hw : weight (a (z - 1)) = 1) :
    a z ≤ z := by
  rw [a_le_self_iff_weight_le_preholes z hz, hw]
  exact one_le_preholes z hz

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1_H2_R1.H1 := by
  intro h1 h2 m hm y hy1 hy2
  have hy_pos : 1 ≤ y := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  by_cases hesc : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2 ^ m ∧ a x = y
  · obtain ⟨k, hk⟩ := h1 m hm y hy1 hy2 hesc
    refine ⟨k, ?_⟩
    rcases le_or_gt 2 (a^[k] y) with hz2 | hz1
    · exact (a_le_self_iff_weight_le_preholes (a^[k] y) hz2).mpr hk
    · have hpos := a_iter_pos y hy_pos k
      have heq1 : a^[k] y = 1 := by omega
      rw [heq1, a_one]
  · have hno : ∀ x : ℕ, 1 ≤ x → x ≤ 2 ^ m → a x ≠ y := by
      intro x hx1 hx2 hxy
      exact hesc ⟨x, hx1, hx2, hxy⟩
    obtain ⟨k, hk⟩ := h2 m hm y hy1 hy2 hno
    refine ⟨k, ?_⟩
    rcases le_or_gt 2 (a^[k] y) with hz2 | hz1
    · exact (a_le_self_iff_weight_le_preholes (a^[k] y) hz2).mpr hk
    · have hpos := a_iter_pos y hy_pos k
      have heq1 : a^[k] y = 1 := by omega
      rw [heq1, a_one]

end OMA.R_oeis_a357961_R1_H2_R1_H1_R1
