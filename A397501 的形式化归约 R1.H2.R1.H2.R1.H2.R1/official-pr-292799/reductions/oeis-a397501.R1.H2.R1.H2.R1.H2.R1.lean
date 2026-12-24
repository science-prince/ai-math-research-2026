import OMAReductions.R_oeis_a397501_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
Reduction of the unmatched-mirror bisection leaf (`oeis-a397501.R1.H2.R1.H2.R1.H2`).

Given an odd composite row `n = 2 * m + 1` with two disjoint interior quarter blocks
`A, B ⊆ Ioo 0 n` (`weight n A = weight n B = 2 ^ (n - 2)`), we decompose the half-row
`range (m + 1)` by mirror-pair incidence:
- `T_AA`, `T_BB`, `T_AB`: mirror pairs `{i, n - i}` met twice by `A ∪ B` (both in `A`,
  both in `B`, or split across `A` and `B`), with `T_2 = T_AA ∪ T_BB ∪ T_AB`;
- `S = S_A ∪ S_B`: mirror pairs met once by `A ∪ B`, partitioned into those met by `A`
  and those met by `B`;
- `T_0`: mirror pairs missed by `A ∪ B` (always containing `0`).

We prove:
1. Exact mirror-balance identity `weight n T_2 = weight n T_0` (so `T_2.Nonempty` and
   `2 ∣ weight n S`) and exact quarter-difference identity
   `2 * weight n T_AA + weight n S_A = 2 * weight n T_BB + weight n S_B`.
2. Complete elimination of the balanced regime `weight n T_AA = weight n T_BB` (where
   `D = S_A` directly bisects `S`), together with symmetry normalization to
   `weight n T_AA < weight n T_BB` (forcing `T_BB.Nonempty` and `weight n S_B < weight n S_A`).
3. Two new infinite joint-digit-projection exclusions for `InteriorPair n`:
   - `n = p ^ a * ell ^ c + 2 = 2 * q ^ b + 3` (`2 < ell`, `14 < q`, `2 ^ (ell ^ c + 1) - 2 < p`),
     generalizing the `c = 0` family to all odd prime powers `ell ^ c` (eliminating `n = 221`
     and 96 further composite rows below 10,000);
   - `n = p ^ a + 4 = 2 ^ k + 3 = q ^ b * 2 ^ (j + 1) + 1 = 3 * r ^ d + 2` (`22 < p`, `2 ≤ k`,
     `2 ^ (2 ^ (j + 1)) - 2 < q`, `r = 11 ∨ 17 ≤ r`), which eliminates `n = 35` (the smallest
     surviving row of the parent leaf).
4. A clean structural split of the remaining asymmetric regime into one-sided unmatched pairs
   (`S_B = ∅`, `H1`) and two-sided asymmetric unmatched pairs (`S_B.Nonempty`, `H2`).
-/

open Finset Nat

namespace OMA.R_oeis_a397501_R1_H2_R1_H2_R1_H2_R1

/-! ## Basic definitions and folded mirror counts -/

private def weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

private def InteriorPair (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ Ioo 0 n ∧ B ⊆ Ioo 0 n ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

private def foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ S then 1 else 0) + (if n - i ∈ S then 1 else 0)

private theorem folded_count_add_le_two {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
    foldedCount n A i + foldedCount n B i ≤ 2 := by
  have h1 : (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) ≤ 1 := by
    by_cases ha : i ∈ A
    · simp [ha, disjoint_left.mp hd ha]
    · by_cases hb : i ∈ B <;> simp [ha, hb]
  have h2 : (if n - i ∈ A then 1 else 0) + (if n - i ∈ B then 1 else 0) ≤ 1 := by
    by_cases ha : n - i ∈ A
    · simp [ha, disjoint_left.mp hd ha]
    · by_cases hb : n - i ∈ B <;> simp [ha, hb]
  unfold foldedCount
  omega

private theorem folded_count_le_two {n : ℕ} (S : Finset ℕ) (i : ℕ) :
    foldedCount n S i ≤ 2 := by
  unfold foldedCount
  by_cases h1 : i ∈ S <;> by_cases h2 : n - i ∈ S <;> simp [h1, h2]

private theorem folded_count_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    foldedCount n S 0 = 0 := by
  have h0 : 0 ∉ S := fun h => (mem_Ioo.mp (hS h)).1.ne' rfl
  have hn : n ∉ S := fun h => (mem_Ioo.mp (hS h)).2.ne rfl
  simp [foldedCount, h0, hn]

private theorem weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 * m + 2)) :
    weight (2 * m + 1) S =
      ∑ i ∈ range (m + 1), foldedCount (2 * m + 1) S i * (2 * m + 1).choose i := by
  let n := 2 * m + 1
  have hpart : S = (S.filter (· ≤ m)) ∪ (S.filter (fun j => ¬ j ≤ m)) := by
    ext j; by_cases h : j ≤ m <;> (simp [h]; try omega)
  have hdis : Disjoint (S.filter (· ≤ m)) (S.filter (fun j => ¬ j ≤ m)) :=
    disjoint_left.mpr fun j hj₁ hj₂ => (mem_filter.mp hj₂).2 (mem_filter.mp hj₁).2
  have hleft : (∑ j ∈ S.filter (· ≤ m), n.choose j) =
      ∑ i ∈ range (m + 1), (if i ∈ S then 1 else 0) * n.choose i := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    congr 1; ext i; simp only [mem_filter, mem_range, Nat.lt_succ_iff]; tauto
  have hright : (∑ j ∈ S.filter (fun j => ¬ j ≤ m), n.choose j) =
      ∑ i ∈ range (m + 1), (if n - i ∈ S then 1 else 0) * n.choose i := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjS := (mem_filter.mp hj).1
      have hjgt := (mem_filter.mp hj).2
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hS hjS))
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [n]; omega), by rwa [Nat.sub_sub_self hjle]⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hS (mem_filter.mp hj₁).1))
      have h2 : j₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hS (mem_filter.mp hj₂).1))
      omega
    · intro i hi
      have hile : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
      have hmem : n - i ∈ S := (mem_filter.mp hi).2
      refine ⟨n - i, mem_filter.mpr ⟨hmem, by dsimp [n]; omega⟩, ?_⟩
      dsimp [n]; omega
    · intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hS (mem_filter.mp hj).1))
      exact (Nat.choose_symm hjle).symm
  calc
    weight n S = (∑ j ∈ S.filter (· ≤ m), n.choose j) +
        (∑ j ∈ S.filter (fun j => ¬ j ≤ m), n.choose j) := by
      unfold weight; conv_lhs => rw [hpart]; exact sum_union hdis
    _ = ∑ i ∈ range (m + 1), foldedCount n S i * n.choose i := by
      rw [hleft, hright, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [foldedCount, add_mul]

private theorem interior_subset_row {n : ℕ} : Ioo 0 n ⊆ range (n + 1) :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt (mem_Ioo.mp hi).2))

private theorem weight_modEq_folded {m p : ℕ} {A : Finset ℕ} (hA : A ⊆ Ioo 0 (2 * m + 1))
    (c : ℕ → ℕ) (hc : ∀ i ∈ range (m + 1), (2 * m + 1).choose i ≡ c i [MOD p]) :
    weight (2 * m + 1) A ≡
      ∑ i ∈ range (m + 1), foldedCount (2 * m + 1) A i * c i [MOD p] := by
  rw [weight_eq_folded (hA.trans interior_subset_row)]
  exact Nat.ModEq.sum fun i hi => Nat.ModEq.mul_left _ (hc i hi)

/-! ## Mirror-pair decomposition and balanced-regime elimination -/

private theorem subset_weight_as_indicator {m : ℕ} {V : Finset ℕ} (hV : V ⊆ range (m + 1)) :
    weight (2 * m + 1) V =
      ∑ i ∈ range (m + 1), (if i ∈ V then 1 else 0) * (2 * m + 1).choose i := by
  have hf : (range (m + 1)).filter (· ∈ V) = V := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hV h, h⟩⟩
  simp only [weight, ite_mul, one_mul, zero_mul, ← sum_filter, hf]

private theorem half_row_sum (m : ℕ) :
    (∑ i ∈ range (m + 1), (2 * m + 1).choose i) = 2 ^ (2 * m) := by
  rw [Nat.sum_range_choose_halfway m, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private theorem mirror_decomposition {m : ℕ} (hm : 0 < m) {A B : Finset ℕ}
    (hA : A ⊆ Ioo 0 (2 * m + 1)) (hB : B ⊆ Ioo 0 (2 * m + 1)) (hdis : Disjoint A B)
    (hWA : weight (2 * m + 1) A = 2 ^ (2 * m - 1))
    (hWB : weight (2 * m + 1) B = 2 ^ (2 * m - 1)) :
    let n := 2 * m + 1
    let T_AA := (range (m + 1)).filter (fun i => i ∈ A ∧ n - i ∈ A)
    let T_BB := (range (m + 1)).filter (fun i => i ∈ B ∧ n - i ∈ B)
    let T_2 := (range (m + 1)).filter (fun i => i ∈ A ∪ B ∧ n - i ∈ A ∪ B)
    let T_0 := (range (m + 1)).filter (fun i => i ∉ A ∪ B ∧ n - i ∉ A ∪ B)
    let S := (range (m + 1)).filter (fun i =>
      (i ∈ A ∪ B ∧ n - i ∉ A ∪ B) ∨ (i ∉ A ∪ B ∧ n - i ∈ A ∪ B))
    let S_A := S.filter (fun i => i ∈ A ∨ n - i ∈ A)
    let S_B := S.filter (fun i => i ∈ B ∨ n - i ∈ B)
    weight n T_2 = weight n T_0 ∧
    T_2.Nonempty ∧
    weight n S_A + weight n S_B = weight n S ∧
    2 * weight n T_AA + weight n S_A = 2 * weight n T_BB + weight n S_B := by
  intro n T_AA T_BB T_2 T_0 S S_A S_B
  let T_AB := (range (m + 1)).filter (fun i => (i ∈ A ∧ n - i ∈ B) ∨ (i ∈ B ∧ n - i ∈ A))
  have hT_AA_sub : T_AA ⊆ range (m + 1) := filter_subset _ _
  have hT_BB_sub : T_BB ⊆ range (m + 1) := filter_subset _ _
  have hT_AB_sub : T_AB ⊆ range (m + 1) := filter_subset _ _
  have hT_2_sub : T_2 ⊆ range (m + 1) := filter_subset _ _
  have hT_0_sub : T_0 ⊆ range (m + 1) := filter_subset _ _
  have hS_sub : S ⊆ range (m + 1) := filter_subset _ _
  have hSA_sub : S_A ⊆ range (m + 1) := (filter_subset _ _).trans hS_sub
  have hSB_sub : S_B ⊆ range (m + 1) := (filter_subset _ _).trans hS_sub
  have hS_split : weight n S_A + weight n S_B = weight n S := by
    rw [subset_weight_as_indicator hSA_sub, subset_weight_as_indicator hSB_sub,
      subset_weight_as_indicator hS_sub, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_mul]
    congr 1
    by_cases h1 : i ∈ A <;> by_cases h2 : n - i ∈ A <;>
      by_cases h3 : i ∈ B <;> by_cases h4 : n - i ∈ B
    all_goals
      try exact absurd h3 (disjoint_left.mp hdis h1)
      try exact absurd h4 (disjoint_left.mp hdis h2)
    all_goals simp [S_A, S_B, S, n, *]
  have hsum_half : weight n T_2 + weight n S + weight n T_0 = 2 ^ (2 * m) := by
    rw [subset_weight_as_indicator hT_2_sub, subset_weight_as_indicator hS_sub,
      subset_weight_as_indicator hT_0_sub, ← sum_add_distrib, ← sum_add_distrib, ← half_row_sum m]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_mul, ← add_mul]
    by_cases h1 : i ∈ A <;> by_cases h2 : n - i ∈ A <;>
      by_cases h3 : i ∈ B <;> by_cases h4 : n - i ∈ B <;>
      simp [T_2, S, T_0, *]
  have hsum_AB : 2 * weight n T_2 + weight n S = 2 ^ (2 * m) := by
    have hpow : 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m) := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      nth_rw 3 [h1]; rw [pow_succ]; omega
    have hfold : weight n A + weight n B = 2 * weight n T_2 + weight n S := by
      rw [weight_eq_folded (hA.trans interior_subset_row),
        weight_eq_folded (hB.trans interior_subset_row),
        subset_weight_as_indicator hT_2_sub, subset_weight_as_indicator hS_sub,
        mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, ← add_mul, ← add_mul]
      congr 1
      by_cases h1 : i ∈ A <;> by_cases h2 : n - i ∈ A <;>
        by_cases h3 : i ∈ B <;> by_cases h4 : n - i ∈ B
      all_goals
        try exact absurd h3 (disjoint_left.mp hdis h1)
        try exact absurd h4 (disjoint_left.mp hdis h2)
      all_goals simp [foldedCount, T_2, S, n, *]
    dsimp only [n] at hfold ⊢
    omega
  have hT2_eq_T0 : weight n T_2 = weight n T_0 := by omega
  have h0_T0 : 0 ∈ T_0 := by
    have h0A : 0 ∉ A := fun h => (mem_Ioo.mp (hA h)).1.ne' rfl
    have h0B : 0 ∉ B := fun h => (mem_Ioo.mp (hB h)).1.ne' rfl
    have hnA : n ∉ A := fun h => (mem_Ioo.mp (hA h)).2.ne rfl
    have hnB : n ∉ B := fun h => (mem_Ioo.mp (hB h)).2.ne rfl
    simp [T_0, h0A, h0B, hnA, hnB]
  have hT0_pos : 0 < weight n T_0 := by
    unfold weight
    calc
      0 < n.choose 0 := by simp
      _ ≤ ∑ i ∈ T_0, n.choose i := single_le_sum (fun _ _ => Nat.zero_le _) h0_T0
  have hT2_ne : T_2.Nonempty := by
    by_contra hempty
    have hE : T_2 = ∅ := not_nonempty_iff_eq_empty.mp hempty
    simp only [weight, hE, sum_empty] at hT2_eq_T0 hT0_pos
    omega
  have hA_decomp : weight n A = 2 * weight n T_AA + weight n T_AB + weight n S_A := by
    rw [weight_eq_folded (hA.trans interior_subset_row),
      subset_weight_as_indicator hT_AA_sub, subset_weight_as_indicator hT_AB_sub,
      subset_weight_as_indicator hSA_sub, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← add_mul, ← add_mul]
    congr 1
    by_cases h1 : i ∈ A <;> by_cases h2 : n - i ∈ A <;>
      by_cases h3 : i ∈ B <;> by_cases h4 : n - i ∈ B
    all_goals
      try exact absurd h3 (disjoint_left.mp hdis h1)
      try exact absurd h4 (disjoint_left.mp hdis h2)
    all_goals simp [foldedCount, T_AA, T_AB, S_A, S, n, *]
  have hB_decomp : weight n B = 2 * weight n T_BB + weight n T_AB + weight n S_B := by
    rw [weight_eq_folded (hB.trans interior_subset_row),
      subset_weight_as_indicator hT_BB_sub, subset_weight_as_indicator hT_AB_sub,
      subset_weight_as_indicator hSB_sub, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← add_mul, ← add_mul]
    congr 1
    by_cases h1 : i ∈ A <;> by_cases h2 : n - i ∈ A <;>
      by_cases h3 : i ∈ B <;> by_cases h4 : n - i ∈ B
    all_goals
      try exact absurd h3 (disjoint_left.mp hdis h1)
      try exact absurd h4 (disjoint_left.mp hdis h2)
    all_goals simp [foldedCount, T_BB, T_AB, S_B, S, n, *]
  exact ⟨hT2_eq_T0, hT2_ne, hS_split, by dsimp only [n] at hA_decomp hB_decomp ⊢; omega⟩

/-! ## Lucas digit projections for new infinite exclusions -/

private theorem choose_modEq_split_pow {p : ℕ} (hp : p.Prime) (a n i : ℕ) :
    n.choose i ≡ (n / p ^ a).choose (i / p ^ a) * (n % p ^ a).choose (i % p ^ a) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction a generalizing n i with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ a ih =>
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := i)
    have h2 := ih (n / p) (i / p)
    have h3 := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := n % p ^ (a + 1)) (k := i % p ^ (a + 1))
    have hmod_n : (n % p ^ (a + 1)) % p = n % p :=
      Nat.mod_mod_of_dvd n (dvd_pow_self p (Nat.succ_ne_zero a))
    have hmod_i : (i % p ^ (a + 1)) % p = i % p :=
      Nat.mod_mod_of_dvd i (dvd_pow_self p (Nat.succ_ne_zero a))
    have hdiv_n : n % p ^ (a + 1) / p = (n / p) % p ^ a := by
      rw [_root_.pow_succ', Nat.mod_mul_right_div_self]
    have hdiv_i : i % p ^ (a + 1) / p = (i / p) % p ^ a := by
      rw [_root_.pow_succ', Nat.mod_mul_right_div_self]
    rw [hmod_n, hmod_i, hdiv_n, hdiv_i] at h3
    have hdiv2_n : n / p / p ^ a = n / p ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← _root_.pow_succ']
    have hdiv2_i : i / p / p ^ a = i / p ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← _root_.pow_succ']
    rw [hdiv2_n, hdiv2_i] at h2
    calc
      n.choose i ≡ (n % p).choose (i % p) * (n / p).choose (i / p) [MOD p] := h1
      _ ≡ (n % p).choose (i % p) *
          ((n / p ^ (a + 1)).choose (i / p ^ (a + 1)) *
            ((n / p) % p ^ a).choose ((i / p) % p ^ a)) [MOD p] := Nat.ModEq.mul_left _ h2
      _ = (n / p ^ (a + 1)).choose (i / p ^ (a + 1)) *
          ((n % p).choose (i % p) * ((n / p) % p ^ a).choose ((i / p) % p ^ a)) := by ring
      _ ≡ (n / p ^ (a + 1)).choose (i / p ^ (a + 1)) *
          (n % p ^ (a + 1)).choose (i % p ^ (a + 1)) [MOD p] := Nat.ModEq.mul_left _ h3.symm

private theorem choose_modEq_affine {p : ℕ} (hp : p.Prime) (a c r i : ℕ) (hr : r < p ^ a) :
    (p ^ a * c + r).choose i ≡ c.choose (i / p ^ a) * r.choose (i % p ^ a) [MOD p] := by
  have h := choose_modEq_split_pow hp a (p ^ a * c + r) i
  have hdiv : (p ^ a * c + r) / p ^ a = c := by
    rw [Nat.mul_add_div (pow_pos hp.pos a), Nat.div_eq_of_lt hr, add_zero]
  have hmod : (p ^ a * c + r) % p ^ a = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rwa [hdiv, hmod] at h

private theorem same_target_of_small_total {p x y t : ℕ} (ht : t < p)
    (hx : x ≡ t [MOD p]) (hy : y ≡ t [MOD p]) (hsum : x + y < 2 * t + p) :
    x = t ∧ y = t := by
  have hxm : x % p = t := by change x % p = t % p at hx; rwa [Nat.mod_eq_of_lt ht] at hx
  have hym : y % p = t := by change y % p = t % p at hy; rwa [Nat.mod_eq_of_lt ht] at hy
  have hxge : t ≤ x := by rw [← hxm]; exact Nat.mod_le x p
  have hyge : t ≤ y := by rw [← hym]; exact Nat.mod_le y p
  have hxlt : x < t + p := by omega
  have hylt : y < t + p := by omega
  have hx_eq : x = t := by
    have hdiv := Nat.div_add_mod x p
    rw [hxm] at hdiv
    have hq : x / p = 0 := by
      by_contra hne
      have : 1 ≤ x / p := Nat.pos_of_ne_zero hne
      nlinarith
    rw [hq] at hdiv; omega
  have hy_eq : y = t := by
    have hdiv := Nat.div_add_mod y p
    rw [hym] at hdiv
    have hq : y / p = 0 := by
      by_contra hne
      have : 1 ≤ y / p := Nat.pos_of_ne_zero hne
      nlinarith
    rw [hq] at hdiv; omega
  exact ⟨hx_eq, hy_eq⟩

private def digitProjection (Q K r i : ℕ) : ℕ :=
  K.choose (i / Q) * r.choose (i % Q)

private theorem sum_digit_projection {Q K r : ℕ} (hQ : r < Q) :
    (∑ i ∈ range (Q * K + r + 1), digitProjection Q K r i) = 2 ^ (K + r) := by
  have hQpos : 0 < Q := by omega
  let S := (range (K + 1)) ×ˢ (range (r + 1))
  have hsupp : (range (Q * K + r + 1)).filter (fun i => digitProjection Q K r i ≠ 0) ⊆
      S.image (fun p => Q * p.1 + p.2) := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    have h1 : i / Q ≤ K := by
      by_contra h
      simp [digitProjection, Nat.choose_eq_zero_of_lt (not_le.mp h)] at hne
    have h2 : i % Q ≤ r := by
      by_contra h
      simp [digitProjection, Nat.choose_eq_zero_of_lt (not_le.mp h)] at hne
    refine mem_image.mpr ⟨(i / Q, i % Q), mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, Nat.div_add_mod i Q⟩
  have hsub : S.image (fun p => Q * p.1 + p.2) ⊆ range (Q * K + r + 1) := by
    intro i hi
    rcases mem_image.mp hi with ⟨⟨j, d⟩, hjd, rfl⟩
    have hj : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hjd).1)
    have hd : d ≤ r := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hjd).2)
    exact mem_range.mpr (by nlinarith)
  have hsum1 : (∑ i ∈ range (Q * K + r + 1), digitProjection Q K r i) =
      ∑ i ∈ S.image (fun p => Q * p.1 + p.2), digitProjection Q K r i := by
    rw [← sum_filter_ne_zero]
    symm
    rw [← sum_filter_ne_zero]
    congr 1; ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi, hne⟩; exact ⟨hsub hi, hne⟩
    · rintro ⟨hi, hne⟩; exact ⟨hsupp (mem_filter.mpr ⟨hi, hne⟩), hne⟩
  rw [hsum1, sum_image]
  · rw [sum_product]
    have hval : ∀ j ∈ range (K + 1), ∀ d ∈ range (r + 1),
        digitProjection Q K r (Q * j + d) = K.choose j * r.choose d := by
      intro j _ d hd
      have hdlt : d < Q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hd)) hQ
      simp [digitProjection, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hdlt, Nat.mod_eq_of_lt hdlt]
    calc
      ∑ x ∈ range (K + 1), ∑ y ∈ range (r + 1), digitProjection Q K r (Q * x + y)
          = ∑ x ∈ range (K + 1), ∑ y ∈ range (r + 1), K.choose x * r.choose y :=
        sum_congr rfl fun j hj => sum_congr rfl fun d hd => hval j hj d hd
      _ = (∑ x ∈ range (K + 1), K.choose x) * (∑ y ∈ range (r + 1), r.choose y) := by
        simp_rw [← mul_sum, ← sum_mul]
      _ = 2 ^ K * 2 ^ r := by rw [Nat.sum_range_choose, Nat.sum_range_choose]
      _ = 2 ^ (K + r) := (pow_add 2 K r).symm
  · intro p₁ hp₁ p₂ hp₂ heq
    have hd₁ : p₁.2 < Q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp₁).2)) hQ
    have hd₂ : p₂.2 < Q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp₂).2)) hQ
    have hdiv := congrArg (· / Q) heq
    have hmod := congrArg (· % Q) heq
    simp only [Nat.mul_add_div hQpos, Nat.div_eq_of_lt hd₁, Nat.div_eq_of_lt hd₂, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hdiv hmod
    exact Prod.ext hdiv hmod

private theorem sum_digit_projection_interior {Q K r : ℕ} (hQ : r < Q) (hn : 0 < Q * K + r) :
    (∑ i ∈ Ioo 0 (Q * K + r), digitProjection Q K r i) + 2 = 2 ^ (K + r) := by
  have hQpos : 0 < Q := by omega
  have h0 : digitProjection Q K r 0 = 1 := by simp [digitProjection]
  have htop : digitProjection Q K r (Q * K + r) = 1 := by
    simp [digitProjection, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hQ, Nat.mod_eq_of_lt hQ]
  have hsplit : range (Q * K + r + 1) =
      insert 0 (insert (Q * K + r) (Ioo 0 (Q * K + r))) := by
    ext i; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h0not : 0 ∉ insert (Q * K + r) (Ioo 0 (Q * K + r)) := by
    simp only [mem_insert, mem_Ioo]; omega
  have htopnot : Q * K + r ∉ Ioo 0 (Q * K + r) := by
    simp only [mem_Ioo]; omega
  have h := sum_digit_projection (K := K) hQ
  rw [hsplit, sum_insert h0not, sum_insert htopnot, h0, htop] at h
  omega

private theorem digit_weight_parity {Q k i : ℕ} (hQ : 1 < Q)
    (hi : i ∈ Ioo 0 (Q * 2 ^ (k + 1) + 1)) :
    digitProjection Q (2 ^ (k + 1)) 1 i ≡
      (if i = 1 ∨ i = Q * 2 ^ (k + 1) then 1 else 0) [MOD 2] := by
  have hQpos : 0 < Q := by omega
  have htop_lt : i < Q * 2 ^ (k + 1) + 1 := (mem_Ioo.mp hi).2
  have hpos : 0 < i := (mem_Ioo.mp hi).1
  by_cases h1 : i = 1
  · subst h1
    simp [digitProjection, Nat.div_eq_of_lt hQ, Nat.mod_eq_of_lt hQ, Nat.ModEq]
  · by_cases htop : i = Q * 2 ^ (k + 1)
    · subst htop
      simp [digitProjection, Nat.mul_div_cancel_left _ hQpos, Nat.mul_mod_right, Nat.ModEq]
    · simp only [h1, htop, or_self, if_false]
      by_cases hq0 : i / Q = 0
      · have hlt : i < Q := by
          by_contra hge
          have : 1 ≤ i / Q := Nat.div_pos (not_lt.mp hge) hQpos
          omega
        have hmod : i % Q = i := Nat.mod_eq_of_lt hlt
        have hgt1 : 1 < i % Q := by omega
        simp [digitProjection, Nat.choose_eq_zero_of_lt hgt1, Nat.ModEq]
      · by_cases hqt : i / Q = 2 ^ (k + 1)
        · have hge : Q * 2 ^ (k + 1) ≤ i := by
            have := Nat.div_add_mod i Q
            rw [hqt] at this; omega
          omega
        · rw [Nat.modEq_zero_iff_dvd]
          exact dvd_mul_of_dvd_left (Nat.prime_two.dvd_choose_pow hq0 hqt) _

private theorem first_count_even_binary_upper_digit {q b k : ℕ}
    (hq : q.Prime) (hb : 0 < b) (hqBig : 2 ^ (2 ^ (k + 1)) - 2 < q)
    {A B : Finset ℕ} (hA : A ⊆ Ioo 0 (q ^ b * 2 ^ (k + 1) + 1))
    (hB : B ⊆ Ioo 0 (q ^ b * 2 ^ (k + 1) + 1)) (hdis : Disjoint A B)
    (hWA : weight (q ^ b * 2 ^ (k + 1) + 1) A = 2 ^ (q ^ b * 2 ^ (k + 1) - 1))
    (hWB : weight (q ^ b * 2 ^ (k + 1) + 1) B = 2 ^ (q ^ b * 2 ^ (k + 1) - 1)) :
    2 ∣ foldedCount (q ^ b * 2 ^ (k + 1) + 1) A 1 ∧
      2 ∣ foldedCount (q ^ b * 2 ^ (k + 1) + 1) B 1 := by
  let Q := q ^ b
  let K := 2 ^ (k + 1)
  let n := Q * K + 1
  let t := 2 ^ (K - 1)
  let _ : Fact q.Prime := ⟨hq⟩
  have hK2 : 2 ≤ K := by
    dsimp [K]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2t : 2 * t = 2 ^ K := by
    dsimp [t]; rw [← _root_.pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hq2 : 2 < q := by
    have h4 : 4 ≤ 2 ^ K := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK2
    dsimp only [K] at h4
    omega
  have hQ1 : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hqTarget : (2 : ℕ) ^ (Q * K - 1) ≡ t [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    push_cast
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
      exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) hd)
    apply mul_left_cancel₀ h2ne
    rw [← _root_.pow_succ', Nat.sub_add_cancel (by nlinarith : 1 ≤ Q * K),
      pow_mul, show (2 : ZMod q) ^ Q = 2 from ZMod.pow_card_pow _]
    have hcast : ((2 ^ K : ℕ) : ZMod q) = ((2 * t : ℕ) : ZMod q) := congrArg Nat.cast h2t.symm
    push_cast at hcast
    exact hcast
  have hproj {S : Finset ℕ} (hWS : weight n S = 2 ^ (Q * K - 1)) :
      (∑ i ∈ S, digitProjection Q K 1 i) ≡ t [MOD q] := by
    have h := Nat.ModEq.sum (s := S) (fun i _ => choose_modEq_affine hq b K 1 i hQ1)
    change weight n S ≡ ∑ i ∈ S, digitProjection Q K 1 i [MOD q] at h
    rw [hWS] at h
    exact h.symm.trans hqTarget
  have hmass := sum_le_sum_of_subset (f := digitProjection Q K 1) (union_subset hA hB)
  rw [sum_union hdis] at hmass
  have htotal := sum_digit_projection_interior (K := K) hQ1 (by nlinarith : 0 < Q * K + 1)
  have hPow : 2 ^ (K + 1) = 4 * t := by rw [pow_succ, ← h2t]; ring
  rw [hPow] at htotal
  have htlt : t < q := by
    have h2t' : 2 * t = 2 ^ 2 ^ (k + 1) := h2t
    omega
  have hsumlt : (∑ i ∈ A, digitProjection Q K 1 i) + (∑ i ∈ B, digitProjection Q K 1 i) < 2 * t + q := by
    have h2t' : 2 * t = 2 ^ 2 ^ (k + 1) := h2t
    change (∑ i ∈ A, digitProjection Q K 1 i) + (∑ i ∈ B, digitProjection Q K 1 i) ≤
      ∑ i ∈ Ioo 0 (Q * K + 1), digitProjection Q K 1 i at hmass
    omega
  obtain ⟨ha, hb'⟩ := same_target_of_small_total htlt (hproj hWA) (hproj hWB) hsumlt
  have ht_even : 2 ∣ t := by
    dsimp [t]
    rw [show K - 1 = (K - 2) + 1 by omega, pow_succ]
    exact dvd_mul_left 2 _
  have hpar {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hEq : (∑ i ∈ S, digitProjection Q K 1 i) = t) :
      2 ∣ foldedCount n S 1 := by
    have h := Nat.ModEq.sum (s := S) (fun i hi => digit_weight_parity hQ1 (hS hi))
    rw [hEq] at h
    have hne : (1 : ℕ) ≠ Q * K := by nlinarith
    have hsum_ite : (∑ i ∈ S, if i = 1 ∨ i = Q * K then 1 else 0) = foldedCount n S 1 := by
      have h1 : ∀ i, (if i = 1 ∨ i = Q * K then (1 : ℕ) else 0) =
          (if i = 1 then 1 else 0) + (if i = Q * K then 1 else 0) := by
        intro i
        split_ifs <;> omega
      simp_rw [h1, sum_add_distrib, sum_ite_eq']
      simp [foldedCount, n]
    rw [hsum_ite] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr ht_even))
  exact ⟨hpar hA ha, hpar hB hb'⟩

/-! ## New infinite Family 4: `n = p ^ a * ell ^ c + 2 = 2 * q ^ b + 3` -/

private def leftMass (f : ℕ → ℕ) : ℕ := 2 * f 1 + f 2

private theorem projection_mod_upper_prime {P ell c i : ℕ} (hP : 2 < P) (hell : ell.Prime)
    (hi : i ∈ Ioo 0 (P * ell ^ c + 2)) :
    digitProjection P (ell ^ c) 2 i ≡
      2 * (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) +
      (if i = P * ell ^ c then 1 else 0) + 2 * (if i = P * ell ^ c + 1 then 1 else 0) [MOD ell] := by
  have hPpos : 0 < P := by omega
  have hCpos : 0 < ell ^ c := pow_pos hell.pos c
  have hpos : 0 < i := (mem_Ioo.mp hi).1
  have hlt : i < P * ell ^ c + 2 := (mem_Ioo.mp hi).2
  have hPne0 : P ≠ 0 := by omega
  have hellne0 : ell ≠ 0 := hell.ne_zero
  by_cases hi1 : i = 1
  · subst hi1
    have hne1 : (1 : ℕ) ≠ P * ell ^ c := by nlinarith
    simp [digitProjection, Nat.div_eq_of_lt (by omega : 1 < P),
      Nat.mod_eq_of_lt (by omega : 1 < P), hne1, hPne0, hellne0, Nat.ModEq]
  · by_cases hi2 : i = 2
    · subst hi2
      have hne1 : (2 : ℕ) ≠ P * ell ^ c := by nlinarith
      have hne2 : (2 : ℕ) ≠ P * ell ^ c + 1 := by nlinarith
      simp [digitProjection, Nat.div_eq_of_lt hP, Nat.mod_eq_of_lt hP, hne1, hne2, Nat.ModEq]
    · by_cases hiC : i = P * ell ^ c
      · subst hiC
        simp [digitProjection, hi1, hi2, Nat.mul_div_cancel_left _ hPpos, Nat.mul_mod_right, Nat.ModEq]
      · by_cases hiC' : i = P * ell ^ c + 1
        · subst hiC'
          have hd : (P * ell ^ c + 1) / P = ell ^ c := by
            rw [Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : 1 < P), add_zero]
          have hm : (P * ell ^ c + 1) % P = 1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < P)]
          simp [digitProjection, hi2, hd, hm, hPne0, hellne0, Nat.ModEq]
        · simp only [hi1, hi2, hiC, hiC', if_false, add_zero, mul_zero]
          by_cases hq0 : i / P = 0
          · have hltP : i < P := by
              by_contra hge
              have : 1 ≤ i / P := Nat.div_pos (not_lt.mp hge) hPpos
              omega
            have hmod : i % P = i := Nat.mod_eq_of_lt hltP
            have hgt2 : 2 < i % P := by omega
            simp [digitProjection, Nat.choose_eq_zero_of_lt hgt2, Nat.ModEq]
          · by_cases hqt : i / P = ell ^ c
            · have hge : P * ell ^ c ≤ i := by
                have := Nat.div_add_mod i P; rw [hqt] at this; omega
              omega
            · rw [Nat.modEq_zero_iff_dvd]
              exact dvd_mul_of_dvd_left (hell.dvd_choose_pow hq0 hqt) _

private theorem sum_projection_mod_upper_prime {P ell c : ℕ} (hP : 2 < P) (hell : ell.Prime)
    {A : Finset ℕ} (hA : A ⊆ Ioo 0 (P * ell ^ c + 2)) :
    (∑ i ∈ A, digitProjection P (ell ^ c) 2 i) ≡
      leftMass (foldedCount (P * ell ^ c + 2) A) [MOD ell] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => projection_mod_upper_prime hP hell (hA hi))
  have h1 : P * ell ^ c + 2 - 1 = P * ell ^ c + 1 := by omega
  have h2 : P * ell ^ c + 2 - 2 = P * ell ^ c := by omega
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq'] at h
  have hring : (((2 * if 1 ∈ A then 1 else 0) + if 2 ∈ A then 1 else 0) +
      if P * ell ^ c ∈ A then 1 else 0) + 2 * (if P * ell ^ c + 1 ∈ A then 1 else 0) =
      leftMass (foldedCount (P * ell ^ c + 2) A) := by
    simp only [leftMass, foldedCount, h1, h2]; ring
  rwa [hring] at h

private def coeffRight (Q i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 3
  else if i = 2 then 3
  else if i = 3 then 1
  else if i = Q then 2
  else if i = Q + 1 then 6
  else 0

private def rightMass (Q : ℕ) (f : ℕ → ℕ) : ℕ :=
  3 * f 1 + 3 * f 2 + f 3 + 2 * f Q + 6 * f (Q + 1)

private theorem mod_right {q b Q i : ℕ} (hq : q.Prime) (hQ : q ^ b = Q)
    (hbig : 3 < Q) (hi : i ∈ range (Q + 2)) :
    (2 * Q + 3).choose i ≡ coeffRight Q i [MOD q] := by
  have h := choose_modEq_affine hq b 2 3 i (hQ.symm ▸ hbig)
  rw [hQ, mul_comm Q 2] at h
  have hle : i ≤ Q + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hQpos : 0 < Q := by omega
  have hQne0 : Q ≠ 0 := by omega
  by_cases h0 : i = 0
  · subst h0; simp [coeffRight, Nat.ModEq]
  · by_cases h1 : i = 1
    · subst h1; simpa [coeffRight, Nat.div_eq_of_lt (by omega : 1 < Q),
        Nat.mod_eq_of_lt (by omega : 1 < Q)] using h
    · by_cases h2 : i = 2
      · subst h2; simpa [coeffRight, Nat.div_eq_of_lt (by omega : 2 < Q),
          Nat.mod_eq_of_lt (by omega : 2 < Q)] using h
      · by_cases h3 : i = 3
        · subst h3; simpa [coeffRight, Nat.div_eq_of_lt hbig, Nat.mod_eq_of_lt hbig] using h
        · by_cases hq0 : i = Q
          · subst hq0
            simpa [coeffRight, h0, h1, h2, h3, Nat.div_self hQpos, Nat.mod_self] using h
          · by_cases hq1 : i = Q + 1
            · subst hq1
              have hd : (Q + 1) / Q = 1 := by
                rw [show Q + 1 = Q * 1 + 1 by omega, Nat.mul_add_div hQpos,
                  Nat.div_eq_of_lt (by omega : 1 < Q)]
              have hm : (Q + 1) % Q = 1 := by
                rw [show Q + 1 = Q * 1 + 1 by omega, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (by omega : 1 < Q)]
              simpa [coeffRight, h0, h1, h2, h3, hq0, hQne0, hd, hm] using h
            · have hi_lt : i < Q := by omega
              have hi_gt3 : 3 < i := by omega
              simp only [coeffRight, h0, h1, h2, h3, hq0, hq1, if_false]
              simpa [Nat.div_eq_of_lt hi_lt, Nat.mod_eq_of_lt hi_lt,
                Nat.choose_eq_zero_of_lt hi_gt3] using h

private theorem sum_mass_right {Q : ℕ} (hQ : 3 < Q) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ i ∈ range (Q + 2), f i * coeffRight Q i) = rightMass Q f := by
  have hsub : ({1, 2, 3, Q, Q + 1} : Finset ℕ) ⊆ range (Q + 2) := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
  rw [← sum_subset hsub]
  · rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
    have hQ0 : Q ≠ 0 := by omega
    have hQ1 : Q ≠ 1 := by omega
    have hQ2 : Q ≠ 2 := by omega
    have hQ3 : Q ≠ 3 := by omega
    have hQ10 : Q + 1 ≠ 0 := by omega
    have hQ11 : Q + 1 ≠ 1 := by omega
    have hQ12 : Q + 1 ≠ 2 := by omega
    have hQ13 : Q + 1 ≠ 3 := by omega
    have hQ1Q : Q + 1 ≠ Q := by omega
    simp only [coeffRight, hQ0, hQ1, hQ2, hQ3, hQ10, hQ11, hQ12, hQ13, hQ1Q,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      ite_true, ite_false]
    unfold rightMass
    ring
  · intro i hi hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    by_cases h0 : i = 0
    · subst h0; simp [hf]
    · simp [coeffRight, h0, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2]

private theorem no_interior_pair_offset2_two_prime_powers {p q ell a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (ha : 0 < a) (hb : 0 < b) (hq14 : 14 < q)
    (hpBig : 2 ^ (ell ^ c + 1) - 2 < p)
    (hLink : p ^ a * ell ^ c + 2 = 2 * q ^ b + 3) :
    ¬ InteriorPair (p ^ a * ell ^ c + 2) := by
  let P := p ^ a
  let C := ell ^ c
  let Q := q ^ b
  let n := P * C + 2
  let t : ℕ := 2 ^ C
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact ell.Prime := ⟨hell⟩
  have hC : 0 < C := pow_pos hell.pos _
  have ht : 2 ≤ t := Nat.le_pow hC
  have hthreshold : t * 2 - 2 < p := by simpa only [pow_succ] using hpBig
  have hP : 2 < P := lt_of_lt_of_le (by omega) (Nat.le_pow ha)
  have hQbig : 3 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hEq : n = 2 * Q + 3 := hLink
  have hpTarget : (2 : ℕ) ^ (n - 2) ≡ t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n - 2 = P * C by dsimp only [n]; omega]
    dsimp only [t]
    push_cast
    rw [pow_mul, show (2 : ZMod p) ^ P = 2 from ZMod.pow_card_pow _]
  have hqTarget : (2 : ℕ) ^ (n - 2) ≡ 8 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    rw [show n - 2 = 2 * Q + 1 by omega]
    push_cast
    rw [pow_succ, pow_mul', show (2 : ZMod q) ^ Q = 2 from ZMod.pow_card_pow _]
    norm_num
  have hprojP {S : Finset ℕ} (hWS : weight n S = 2 ^ (n - 2)) :
      (∑ i ∈ S, digitProjection P C 2 i) ≡ t [MOD p] := by
    have h := Nat.ModEq.sum (s := S) (fun i _ => choose_modEq_affine hp a C 2 i hP)
    change weight n S ≡ ∑ i ∈ S, digitProjection P C 2 i [MOD p] at h
    rw [hWS] at h
    exact h.symm.trans hpTarget
  change ¬ InteriorPair n
  rintro ⟨A, B, hA, hB, hdis, hWA, hWB⟩
  have hmassP := sum_le_sum_of_subset (f := digitProjection P C 2) (union_subset hA hB)
  rw [sum_union hdis] at hmassP
  have htotalP := sum_digit_projection_interior (K := C) hP (by omega : 0 < P * C + 2)
  have hPow : (2 : ℕ) ^ (C + 2) = 4 * t := by dsimp only [t]; rw [pow_add]; norm_num; rw [mul_comm]
  rw [hPow] at htotalP
  change (∑ i ∈ Ioo 0 n, digitProjection P C 2 i) + 2 = 4 * t at htotalP
  obtain ⟨hPA, hPB⟩ := same_target_of_small_total (show t < p by omega) (hprojP hWA) (hprojP hWB)
    (by omega)
  have hModEll : t ≡ 2 [MOD ell] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ ell).mp
    dsimp only [t]
    push_cast
    exact ZMod.pow_card_pow (2 : ZMod ell)
  have ham := (sum_projection_mod_upper_prime (c := c) hP hell hA).symm.trans (hPA ▸ hModEll)
  have hbm := (sum_projection_mod_upper_prime (c := c) hP hell hB).symm.trans (hPB ▸ hModEll)
  have hqMass {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWS : weight n S = 2 ^ (n - 2)) :
      rightMass Q (foldedCount n S) ≡ 8 [MOD q] := by
    have hS' : S ⊆ Ioo 0 (2 * (Q + 1) + 1) := by simpa [show 2 * (Q + 1) + 1 = n by omega] using hS
    have h := weight_modEq_folded (m := Q + 1) hS' (coeffRight Q)
      (fun _ hi => mod_right hq (rfl : q ^ b = Q) hQbig hi)
    rw [show 2 * (Q + 1) + 1 = n by omega,
      sum_mass_right hQbig _ (folded_count_zero hS), hWS] at h
    exact h.symm.trans hqTarget
  have hcap (i : ℕ) := folded_count_add_le_two (n := n) hdis i
  have hrsum : rightMass Q (foldedCount n A) + rightMass Q (foldedCount n B) < 2 * 8 + q := by
    have h1 := hcap 1; have h2 := hcap 2; have h3 := hcap 3
    have h4 := hcap Q; have h5 := hcap (Q + 1)
    unfold rightMass
    omega
  obtain ⟨hrA, hrB⟩ := same_target_of_small_total (by omega : 8 < q)
    (hqMass hA hWA) (hqMass hB hWB) hrsum
  have hlA : leftMass (foldedCount n A) = 2 := by
    have hle : leftMass (foldedCount n A) ≤ 4 := by
      unfold leftMass; unfold rightMass at hrA; have := folded_count_le_two (n := n) A 1; omega
    have hmod : leftMass (foldedCount n A) % ell = 2 % ell := ham
    rw [Nat.mod_eq_of_lt hell2] at hmod
    have hge : 2 ≤ leftMass (foldedCount n A) := by rw [← hmod]; exact Nat.mod_le _ _
    have hlt : leftMass (foldedCount n A) < 2 + ell := by omega
    by_contra hne
    have hdiff : ell ∣ leftMass (foldedCount n A) - 2 := by
      have h1 : leftMass (foldedCount n A) % ell = 2 % ell := by
        rw [hmod, Nat.mod_eq_of_lt hell2]
      exact (Nat.modEq_iff_dvd' hge).mp h1.symm
    have hpos : 0 < leftMass (foldedCount n A) - 2 := by omega
    have := Nat.le_of_dvd hpos hdiff
    omega
  have hlB : leftMass (foldedCount n B) = 2 := by
    have hle : leftMass (foldedCount n B) ≤ 4 := by
      unfold leftMass; unfold rightMass at hrB; have := folded_count_le_two (n := n) B 1; omega
    have hmod : leftMass (foldedCount n B) % ell = 2 % ell := hbm
    rw [Nat.mod_eq_of_lt hell2] at hmod
    have hge : 2 ≤ leftMass (foldedCount n B) := by rw [← hmod]; exact Nat.mod_le _ _
    have hlt : leftMass (foldedCount n B) < 2 + ell := by omega
    by_contra hne
    have hdiff : ell ∣ leftMass (foldedCount n B) - 2 := by
      have h1 : leftMass (foldedCount n B) % ell = 2 % ell := by
        rw [hmod, Nat.mod_eq_of_lt hell2]
      exact (Nat.modEq_iff_dvd' hge).mp h1.symm
    have hpos : 0 < leftMass (foldedCount n B) - 2 := by omega
    have := Nat.le_of_dvd hpos hdiff
    omega
  have h1 := hcap 1; have h2 := hcap 2; have h3 := hcap 3
  have h4 := hcap Q; have h5 := hcap (Q + 1)
  unfold leftMass at hlA hlB
  unfold rightMass at hrA hrB
  omega

/-! ## New parametric Family 5: `n = p^a + 4 = 2^k + 3 = q^b * 2^(j+1) + 1 = 3 * r^d + 2` -/

private def coeffOff4 (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 4
  else if i = 2 then 6
  else if i = 3 then 4
  else if i = 4 then 1
  else 0

private def massOff4 (f : ℕ → ℕ) : ℕ :=
  4 * f 1 + 6 * f 2 + 4 * f 3 + f 4

private theorem mod_off4 {p a m i : ℕ} (hp : p.Prime) (hp22 : 22 < p) (ha : 0 < a)
    (hm : 2 * m + 1 = p ^ a + 4) (hi : i ∈ range (m + 1)) :
    (2 * m + 1).choose i ≡ coeffOff4 i [MOD p] := by
  have hP : 22 < p ^ a := lt_of_lt_of_le hp22 (Nat.le_pow ha)
  have h4 : 4 < p ^ a := by omega
  have h := choose_modEq_affine hp a 1 4 i h4
  rw [mul_one, ← hm] at h
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi_lt : i < p ^ a := by omega
  rw [Nat.div_eq_of_lt hi_lt, Nat.mod_eq_of_lt hi_lt, Nat.choose_zero_right, one_mul] at h
  by_cases h0 : i = 0
  · subst h0; simpa [coeffOff4] using h
  · by_cases h1 : i = 1
    · subst h1; simpa [coeffOff4] using h
    · by_cases h2 : i = 2
      · subst h2; simpa [coeffOff4, show Nat.choose 4 2 = 6 by decide] using h
      · by_cases h3 : i = 3
        · subst h3; simpa [coeffOff4] using h
        · by_cases h4' : i = 4
          · subst h4'; simpa [coeffOff4] using h
          · have hgt : 4 < i := by omega
            simpa [coeffOff4, h0, h1, h2, h3, h4', Nat.choose_eq_zero_of_lt hgt] using h

private theorem sum_mass_off4 {m : ℕ} (hm : 4 ≤ m) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ i ∈ range (m + 1), f i * coeffOff4 i) = massOff4 f := by
  have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ range (m + 1) := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
  rw [← sum_subset hsub]
  · simp [coeffOff4, massOff4]; ring
  · intro i _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    by_cases h0 : i = 0
    · subst h0; simp [hf]
    · simp [coeffOff4, h0, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

private def coeffBin3 (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 1
  else if i = 2 then 1
  else if i = 3 then 1
  else 0

private theorem mod_bin3 {k m i : ℕ} (hk : 2 ≤ k) (hm : 2 * m + 1 = 2 ^ k + 3)
    (hi : i ∈ range (m + 1)) :
    (2 * m + 1).choose i ≡ coeffBin3 i [MOD 2] := by
  have h2k : 4 ≤ 2 ^ k := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h3 : 3 < 2 ^ k := by omega
  have h := choose_modEq_affine Nat.prime_two k 1 3 i h3
  rw [mul_one, ← hm] at h
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi_lt : i < 2 ^ k := by omega
  rw [Nat.div_eq_of_lt hi_lt, Nat.mod_eq_of_lt hi_lt, Nat.choose_zero_right, one_mul] at h
  by_cases h0 : i = 0
  · subst h0; simpa [coeffBin3] using h
  · by_cases h1 : i = 1
    · subst h1; exact (by simpa [coeffBin3] using h : (2 * m + 1).choose 1 ≡ 3 [MOD 2]).trans (by decide)
    · by_cases h2 : i = 2
      · subst h2; exact (by simpa [coeffBin3] using h : (2 * m + 1).choose 2 ≡ 3 [MOD 2]).trans (by decide)
      · by_cases h3' : i = 3
        · subst h3'; simpa [coeffBin3] using h
        · have hgt : 3 < i := by omega
          simpa [coeffBin3, h0, h1, h2, h3', Nat.choose_eq_zero_of_lt hgt] using h

private theorem sum_mass_bin3 {m : ℕ} (hm : 3 ≤ m) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ i ∈ range (m + 1), f i * coeffBin3 i) = f 1 + f 2 + f 3 := by
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ range (m + 1) := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
  rw [← sum_subset hsub]
  · simp [coeffBin3]; ring
  · intro i _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    by_cases h0 : i = 0
    · subst h0; simp [hf]
    · simp [coeffBin3, h0, hnot.1, hnot.2.1, hnot.2.2]

private def coeffTriple2 (R i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 2
  else if i = 2 then 1
  else if i = R then 3
  else if i = R + 1 then 6
  else if i = R + 2 then 3
  else 0

private def massTriple2 (R : ℕ) (f : ℕ → ℕ) : ℕ :=
  2 * f 1 + f 2 + 3 * f R + 6 * f (R + 1) + 3 * f (R + 2)

private theorem mod_triple2 {r d R m i : ℕ} (hr : r.Prime) (hR : r ^ d = R) (hRbig : 5 < R)
    (hm : 2 * m + 1 = 3 * R + 2) (hi : i ∈ range (m + 1)) :
    (2 * m + 1).choose i ≡ coeffTriple2 R i [MOD r] := by
  have h := choose_modEq_affine hr d 3 2 i (by rw [hR]; omega)
  rw [hR, mul_comm R 3, ← hm] at h
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi_lt2R : i < 2 * R := by omega
  have hRpos : 0 < R := by omega
  have hRne0 : R ≠ 0 := by omega
  by_cases h0 : i = 0
  · subst h0; simp [coeffTriple2, Nat.ModEq]
  · by_cases h1 : i = 1
    · subst h1; simpa [coeffTriple2, Nat.div_eq_of_lt (by omega : 1 < R),
        Nat.mod_eq_of_lt (by omega : 1 < R)] using h
    · by_cases h2 : i = 2
      · subst h2; simpa [coeffTriple2, Nat.div_eq_of_lt (by omega : 2 < R),
          Nat.mod_eq_of_lt (by omega : 2 < R)] using h
      · by_cases hR0 : i = R
        · subst hR0
          simpa [coeffTriple2, h0, h1, h2, Nat.div_self hRpos, Nat.mod_self] using h
        · by_cases hR1 : i = R + 1
          · subst hR1
            have hd : (R + 1) / R = 1 := by
              rw [show R + 1 = R * 1 + 1 by omega, Nat.mul_add_div hRpos,
                Nat.div_eq_of_lt (by omega : 1 < R)]
            have hm' : (R + 1) % R = 1 := by
              rw [show R + 1 = R * 1 + 1 by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : 1 < R)]
            simpa [coeffTriple2, h0, h1, h2, hR0, hRne0, hd, hm'] using h
          · by_cases hR2 : i = R + 2
            · subst hR2
              have hd : (R + 2) / R = 1 := by
                rw [show R + 2 = R * 1 + 2 by omega, Nat.mul_add_div hRpos,
                  Nat.div_eq_of_lt (by omega : 2 < R)]
              have hm' : (R + 2) % R = 2 := by
                rw [show R + 2 = R * 1 + 2 by omega, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (by omega : 2 < R)]
              simpa [coeffTriple2, h0, h1, h2, hR0, hR1, hRne0, hd, hm'] using h
            · simp only [coeffTriple2, h0, h1, h2, hR0, hR1, hR2, if_false]
              by_cases hltR : i < R
              · have hgt2 : 2 < i := by omega
                simpa [Nat.div_eq_of_lt hltR, Nat.mod_eq_of_lt hltR,
                  Nat.choose_eq_zero_of_lt hgt2] using h
              · have hdiv1 : i / R = 1 := by
                  have hge : R ≤ i := not_lt.mp hltR
                  have hle1 : i / R ≤ 1 := by
                    by_contra hgt1
                    have hge2 : 2 ≤ i / R := by omega
                    have hmul : 2 * R ≤ R * (i / R) := by nlinarith
                    have := Nat.div_add_mod i R
                    omega
                  have hge1 : 1 ≤ i / R := Nat.div_pos hge hRpos
                  omega
                have hmod_gt2 : 2 < i % R := by
                  have := Nat.div_add_mod i R
                  rw [hdiv1] at this; omega
                simpa [hdiv1, Nat.choose_eq_zero_of_lt hmod_gt2] using h

private theorem sum_mass_triple2 {R m : ℕ} (hRbig : 5 < R) (hm : 2 * m + 1 = 3 * R + 2)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ i ∈ range (m + 1), f i * coeffTriple2 R i) = massTriple2 R f := by
  have hsub : ({1, 2, R, R + 1, R + 2} : Finset ℕ) ⊆ range (m + 1) := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
  rw [← sum_subset hsub]
  · rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
    have hR0 : R ≠ 0 := by omega
    have hR1 : R ≠ 1 := by omega
    have hR2 : R ≠ 2 := by omega
    have hR10 : R + 1 ≠ 0 := by omega
    have hR11 : R + 1 ≠ 1 := by omega
    have hR12 : R + 1 ≠ 2 := by omega
    have hR1R : R + 1 ≠ R := by omega
    have hR20 : R + 2 ≠ 0 := by omega
    have hR21 : R + 2 ≠ 1 := by omega
    have hR22 : R + 2 ≠ 2 := by omega
    have hR2R : R + 2 ≠ R := by omega
    have hR2R1 : R + 2 ≠ R + 1 := by omega
    simp only [coeffTriple2, hR0, hR1, hR2, hR10, hR11, hR12, hR1R, hR20, hR21, hR22, hR2R, hR2R1,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ite_true, ite_false]
    unfold massTriple2
    ring
  · intro i _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    by_cases h0 : i = 0
    · subst h0; simp [hf]
    · simp [coeffTriple2, h0, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2]

private theorem no_interior_pair_offset4_binary_triple {p q r a b d k j n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp22 : 22 < p) (ha : 0 < a) (hk : 2 ≤ k) (hb : 0 < b)
    (hqBig : 2 ^ (2 ^ (j + 1)) - 2 < q) (hd : 0 < d) (hrBig : r = 11 ∨ 17 ≤ r)
    (h1 : n = p ^ a + 4) (h2 : n = 2 ^ k + 3)
    (h3 : n = q ^ b * 2 ^ (j + 1) + 1) (h4 : n = 3 * r ^ d + 2) :
    ¬ InteriorPair n := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hP22 : 22 < p ^ a := lt_of_lt_of_le hp22 (Nat.le_pow ha)
  have hR11 : 11 ≤ r ^ d := le_trans (by omega : 11 ≤ r) (Nat.le_pow hd)
  have hn_odd : Odd n := by
    refine ⟨q ^ b * 2 ^ j, ?_⟩
    rw [h3, pow_succ]; ring
  obtain ⟨m, hm'⟩ := hn_odd
  have hm : 2 * m + 1 = n := by omega
  have hm4 : 4 ≤ m := by omega
  rintro ⟨A, B, hA, hB, hdis, hWA, hWB⟩
  -- 1. Mod q: 2 ∣ f(1) for both A and B
  have hWA' : weight (q ^ b * 2 ^ (j + 1) + 1) A = 2 ^ (q ^ b * 2 ^ (j + 1) - 1) := by
    rw [← h3, hWA]; congr 1; omega
  have hWB' : weight (q ^ b * 2 ^ (j + 1) + 1) B = 2 ^ (q ^ b * 2 ^ (j + 1) - 1) := by
    rw [← h3, hWB]; congr 1; omega
  obtain ⟨hEvenA1, hEvenB1⟩ := first_count_even_binary_upper_digit hq hb hqBig
    (h3 ▸ hA) (h3 ▸ hB) hdis hWA' hWB'
  rw [← h3] at hEvenA1 hEvenB1
  -- 2. Mod 2: 2 ∣ f(1) + f(2) + f(3) for both A and B
  have hBin {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWS : weight n S = 2 ^ (n - 2)) :
      2 ∣ foldedCount n S 1 + foldedCount n S 2 + foldedCount n S 3 := by
    have h := weight_modEq_folded (m := m) (p := 2) (hm.symm ▸ hS) coeffBin3
      (fun _ hi => mod_bin3 hk (hm.trans h2) hi)
    rw [hm, sum_mass_bin3 (by omega) _ (folded_count_zero hS), hWS] at h
    have h2dvd : 2 ∣ 2 ^ (n - 2) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2dvd))
  have hBinA := hBin hA hWA
  have hBinB := hBin hB hWB
  -- 3. Mod p: massOff4 = 8 for both A and B
  have hpTarget : (2 : ℕ) ^ (n - 2) ≡ 8 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n - 2 = p ^ a + 2 by omega]
    push_cast
    rw [pow_add, show (2 : ZMod p) ^ (p ^ a) = 2 from ZMod.pow_card_pow _]
    norm_num
  have hOff4 {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWS : weight n S = 2 ^ (n - 2)) :
      massOff4 (foldedCount n S) ≡ 8 [MOD p] := by
    have h := weight_modEq_folded (m := m) (p := p) (hm.symm ▸ hS) coeffOff4
      (fun _ hi => mod_off4 hp hp22 ha (hm.trans h1) hi)
    rw [hm, sum_mass_off4 hm4 _ (folded_count_zero hS), hWS] at h
    exact h.symm.trans hpTarget
  have hcap (i : ℕ) := folded_count_add_le_two (n := n) hdis i
  have hsum4 : massOff4 (foldedCount n A) + massOff4 (foldedCount n B) < 2 * 8 + p := by
    have h1' := hcap 1; have h2' := hcap 2; have h3' := hcap 3; have h4' := hcap 4
    unfold massOff4; omega
  obtain ⟨h4A, h4B⟩ := same_target_of_small_total (by omega : 8 < p)
    (hOff4 hA hWA) (hOff4 hB hWB) hsum4
  -- Combine 1, 2, 3: at least one of A, B has f(1) = 0 ∧ f(2) = 0
  have hzero12 : (foldedCount n A 1 = 0 ∧ foldedCount n A 2 = 0) ∨
      (foldedCount n B 1 = 0 ∧ foldedCount n B 2 = 0) := by
    obtain ⟨uA, huA⟩ := hEvenA1
    obtain ⟨uB, huB⟩ := hEvenB1
    obtain ⟨vA, hvA⟩ := hBinA
    obtain ⟨vB, hvB⟩ := hBinB
    have h1' := hcap 1; have h2' := hcap 2; have h3' := hcap 3; have h4' := hcap 4
    unfold massOff4 at h4A h4B
    omega
  -- 4. Mod r: 3 * X ≡ 8 [MOD r] with X ≤ 8, impossible for r = 11 or r ≥ 17
  have hrTarget : (2 : ℕ) ^ (n - 2) ≡ 8 [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
    rw [show n - 2 = r ^ d * 3 by omega]
    push_cast
    rw [pow_mul, show (2 : ZMod r) ^ (r ^ d) = 2 from ZMod.pow_card_pow _]
    norm_num
  have hcontra {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWS : weight n S = 2 ^ (n - 2))
      (hf1 : foldedCount n S 1 = 0) (hf2 : foldedCount n S 2 = 0) : False := by
    let R := r ^ d
    have h := weight_modEq_folded (m := m) (p := r) (hm.symm ▸ hS) (coeffTriple2 R)
      (fun _ hi => mod_triple2 hr rfl (by omega) (hm.trans h4) hi)
    rw [hm, sum_mass_triple2 (by omega) (hm.trans h4) _ (folded_count_zero hS), hWS] at h
    have hmod : massTriple2 R (foldedCount n S) ≡ 8 [MOD r] := h.symm.trans hrTarget
    unfold massTriple2 at hmod
    rw [hf1, hf2] at hmod
    set X := foldedCount n S R + 2 * foldedCount n S (R + 1) + foldedCount n S (R + 2)
    have hXle : X ≤ 8 := by
      have := folded_count_le_two (n := n) S R
      have := folded_count_le_two (n := n) S (R + 1)
      have := folded_count_le_two (n := n) S (R + 2)
      omega
    have h3X : 3 * X ≡ 8 [MOD r] := by
      have heq : 2 * 0 + 0 + 3 * foldedCount n S R + 6 * foldedCount n S (R + 1) +
          3 * foldedCount n S (R + 2) = 3 * X := by omega
      rwa [← heq]
    have hmod' : (3 * X) % r = 8 % r := h3X
    rcases hrBig with rfl | hr17
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : 8 < r)] at hmod'
      have hdiv := Nat.div_add_mod (3 * X) r
      rw [hmod'] at hdiv
      have hq0 : 3 * X / r = 0 := by
        by_contra hne
        have : 1 ≤ 3 * X / r := Nat.pos_of_ne_zero hne
        nlinarith
      rw [hq0] at hdiv
      omega
  rcases hzero12 with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · exact hcontra hA hWA hf1 hf2
  · exact hcontra hB hWB hf1 hf2

private def ExcludedByNewJointProjections (n : ℕ) : Prop :=
  (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
    14 < q ∧ 2 ^ (ell ^ c + 1) - 2 < p ∧
    n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3) ∨
  (∃ p q r a b d k j : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 22 < p ∧ 0 < a ∧ 2 ≤ k ∧ 0 < b ∧
    2 ^ (2 ^ (j + 1)) - 2 < q ∧ 0 < d ∧ (r = 11 ∨ 17 ≤ r) ∧
    n = p ^ a + 4 ∧ n = 2 ^ k + 3 ∧ n = q ^ b * 2 ^ (j + 1) + 1 ∧ n = 3 * r ^ d + 2)

private theorem no_interior_pair_of_new_projections {n : ℕ}
    (h : ExcludedByNewJointProjections n) : ¬ InteriorPair n := by
  rcases h with ⟨p, q, ell, a, b, c, hp, hq, hell, hell2, ha, hb, hq14, hpBig, rfl, hLink⟩ |
    ⟨p, q, r, a, b, d, k, j, hp, hq, hr, hp22, ha, hk, hb, hqBig, hd, hrBig, h1, h2, h3, h4⟩
  · exact no_interior_pair_offset2_two_prime_powers hp hq hell hell2 ha hb hq14 hpBig hLink
  · exact no_interior_pair_offset4_binary_triple hp hq hr hp22 ha hk hb hqBig hd hrBig h1 h2 h3 h4

/-! ## Reduced hypotheses and main reduction theorem -/

/-- One-sided asymmetric unmatched regime (`S_B = ∅`): every unmatched mirror pair lies in `A`,
`weight n T_AA < weight n T_BB`, `weight n T_2 = weight n T_0`, and
`weight n S = 2 * (weight n T_BB - weight n T_AA)`, after interior compression and the
unified joint-digit-projection exclusions (including `n = 35` and `n = p^a * ell^c + 2 = 2 * q^b + 3`). -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    let n := 2 * m + 1
    ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        2 ^ (ell ^ c + 1) - 2 < p ∧ 2 ^ (2 ^ (k + 1)) - 2 < q ∧
        n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
      (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        14 < q ∧ 2 ^ (ell ^ c + 1) - 2 < p ∧
        n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3) ∨
      (∃ p q r a b d k j : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 22 < p ∧ 0 < a ∧ 2 ≤ k ∧ 0 < b ∧
        2 ^ (2 ^ (j + 1)) - 2 < q ∧ 0 < d ∧ (r = 11 ∨ 17 ≤ r) ∧
        n = p ^ a + 4 ∧ n = 2 ^ k + 3 ∧ n = q ^ b * 2 ^ (j + 1) + 1 ∧ n = 3 * r ^ d + 2))) →
    ∀ A B : Finset ℕ, A ⊆ Ioo 0 n → B ⊆ Ioo 0 n → Disjoint A B →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) → (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) →
      let T_AA := (range (m + 1)).filter (fun i => i ∈ A ∧ n - i ∈ A)
      let T_BB := (range (m + 1)).filter (fun i => i ∈ B ∧ n - i ∈ B)
      let T_2 := (range (m + 1)).filter (fun i => i ∈ A ∪ B ∧ n - i ∈ A ∪ B)
      let T_0 := (range (m + 1)).filter (fun i => i ∉ A ∪ B ∧ n - i ∉ A ∪ B)
      let S := (range (m + 1)).filter (fun i =>
        (i ∈ A ∪ B ∧ n - i ∉ A ∪ B) ∨ (i ∉ A ∪ B ∧ n - i ∈ A ∪ B))
      S.Nonempty → S.filter (fun i => i ∈ B ∨ n - i ∈ B) = ∅ →
      (∑ i ∈ T_2, n.choose i) = (∑ i ∈ T_0, n.choose i) →
      (∑ i ∈ T_AA, n.choose i) < (∑ i ∈ T_BB, n.choose i) →
      (∑ i ∈ S, n.choose i) = 2 * ((∑ i ∈ T_BB, n.choose i) - (∑ i ∈ T_AA, n.choose i)) →
      ∃ D : Finset ℕ, D ⊆ S ∧ (2 * ∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i

/-- Two-sided asymmetric unmatched regime (`S_A.Nonempty ∧ S_B.Nonempty`): both blocks have
unmatched mirror pairs with strict asymmetry `weight n T_AA < weight n T_BB` and
`weight n S_B < weight n S_A`, satisfying
`weight n S_A - weight n S_B = 2 * (weight n T_BB - weight n T_AA)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    let n := 2 * m + 1
    ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        2 ^ (ell ^ c + 1) - 2 < p ∧ 2 ^ (2 ^ (k + 1)) - 2 < q ∧
        n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
      (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        14 < q ∧ 2 ^ (ell ^ c + 1) - 2 < p ∧
        n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3) ∨
      (∃ p q r a b d k j : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 22 < p ∧ 0 < a ∧ 2 ≤ k ∧ 0 < b ∧
        2 ^ (2 ^ (j + 1)) - 2 < q ∧ 0 < d ∧ (r = 11 ∨ 17 ≤ r) ∧
        n = p ^ a + 4 ∧ n = 2 ^ k + 3 ∧ n = q ^ b * 2 ^ (j + 1) + 1 ∧ n = 3 * r ^ d + 2))) →
    ∀ A B : Finset ℕ, A ⊆ Ioo 0 n → B ⊆ Ioo 0 n → Disjoint A B →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) → (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) →
      let T_AA := (range (m + 1)).filter (fun i => i ∈ A ∧ n - i ∈ A)
      let T_BB := (range (m + 1)).filter (fun i => i ∈ B ∧ n - i ∈ B)
      let T_2 := (range (m + 1)).filter (fun i => i ∈ A ∪ B ∧ n - i ∈ A ∪ B)
      let T_0 := (range (m + 1)).filter (fun i => i ∉ A ∪ B ∧ n - i ∉ A ∪ B)
      let S := (range (m + 1)).filter (fun i =>
        (i ∈ A ∪ B ∧ n - i ∉ A ∪ B) ∨ (i ∉ A ∪ B ∧ n - i ∈ A ∪ B))
      let S_A := S.filter (fun i => i ∈ A ∨ n - i ∈ A)
      let S_B := S.filter (fun i => i ∈ B ∨ n - i ∈ B)
      S_A.Nonempty → S_B.Nonempty →
      (∑ i ∈ T_2, n.choose i) = ∑ i ∈ T_0, n.choose i →
      (∑ i ∈ T_AA, n.choose i) < ∑ i ∈ T_BB, n.choose i →
      (∑ i ∈ S_A, n.choose i) - ∑ i ∈ S_B, n.choose i =
        2 * ((∑ i ∈ T_BB, n.choose i) - ∑ i ∈ T_AA, n.choose i) →
      ∃ D : Finset ℕ, D ⊆ S ∧ (2 * ∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm n hprime hmod hcomp hjoint A B hA hB hdis hWA hWB S hSne
  have hpair : InteriorPair n := ⟨A, B, hA, hB, hdis, hWA, hWB⟩
  have hnew : ¬ ExcludedByNewJointProjections n :=
    fun h => no_interior_pair_of_new_projections h hpair
  have hcomp' : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := fun p e b hp hp2 he hb hf =>
    ⟨(hmod p e b hp he hb hf).1, hcomp p e b hp hp2 he hb hf⟩
  have hproj : ¬ ((∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
      2 ^ (ell ^ c + 1) - 2 < p ∧ 2 ^ (2 ^ (k + 1)) - 2 < q ∧
      n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
    (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
      14 < q ∧ 2 ^ (ell ^ c + 1) - 2 < p ∧
      n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3) ∨
    (∃ p q r a b d k j : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 22 < p ∧ 0 < a ∧ 2 ≤ k ∧ 0 < b ∧
      2 ^ (2 ^ (j + 1)) - 2 < q ∧ 0 < d ∧ (r = 11 ∨ 17 ≤ r) ∧
      n = p ^ a + 4 ∧ n = 2 ^ k + 3 ∧ n = q ^ b * 2 ^ (j + 1) + 1 ∧ n = 3 * r ^ d + 2)) := by
    rintro (h3 | h4 | h5)
    · exact hjoint (Or.inr (Or.inr h3))
    · exact hnew (Or.inl h4)
    · exact hnew (Or.inr h5)
  have hT_sub : n - 2 = 2 * m - 1 := by dsimp [n]; omega
  have hdecomp := mirror_decomposition hm hA hB hdis
    (by simpa only [weight, hT_sub] using hWA) (by simpa only [weight, hT_sub] using hWB)
  dsimp only at hdecomp
  obtain ⟨hT2_T0, _, hS_split, hbal⟩ := hdecomp
  let T_AA := (range (m + 1)).filter (fun i => i ∈ A ∧ n - i ∈ A)
  let T_BB := (range (m + 1)).filter (fun i => i ∈ B ∧ n - i ∈ B)

  let S_A := S.filter (fun i => i ∈ A ∨ n - i ∈ A)
  let S_B := S.filter (fun i => i ∈ B ∨ n - i ∈ B)
  have hresolve : ∀ X Y : Finset ℕ,
      X ⊆ Ioo 0 n → Y ⊆ Ioo 0 n → Disjoint X Y →
      (∑ i ∈ X, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ Y, n.choose i) = 2 ^ (n - 2) →
      let T_XX := (range (m + 1)).filter (fun i => i ∈ X ∧ n - i ∈ X)
      let T_YY := (range (m + 1)).filter (fun i => i ∈ Y ∧ n - i ∈ Y)
      let S_XY := (range (m + 1)).filter (fun i =>
        (i ∈ X ∪ Y ∧ n - i ∉ X ∪ Y) ∨ (i ∉ X ∪ Y ∧ n - i ∈ X ∪ Y))
      S_XY.Nonempty →
      (∑ i ∈ T_XX, n.choose i) < (∑ i ∈ T_YY, n.choose i) →
      ∃ D : Finset ℕ, D ⊆ S_XY ∧ (2 * ∑ i ∈ D, n.choose i) = ∑ i ∈ S_XY, n.choose i := by
    intro X Y hX hY hdisXY hWX hWY T_XX T_YY S_XY hSXY_ne hlt
    have hdXY := mirror_decomposition hm hX hY hdisXY
      (by simpa only [weight, hT_sub] using hWX) (by simpa only [weight, hT_sub] using hWY)
    dsimp only at hdXY
    obtain ⟨hT2_T0', _, hS_split', hbal'⟩ := hdXY
    let S_X := S_XY.filter (fun i => i ∈ X ∨ n - i ∈ X)
    let S_Y := S_XY.filter (fun i => i ∈ Y ∨ n - i ∈ Y)
    have hSX_gt : weight n S_Y < weight n S_X := by
      dsimp only [n, T_XX, T_YY, S_XY, S_X, S_Y, weight] at hlt hbal' ⊢
      omega
    have hSX_ne : S_X.Nonempty := by
      by_contra hempty
      have hE : S_X = ∅ := not_nonempty_iff_eq_empty.mp hempty
      simp [weight, hE] at hSX_gt
    by_cases hSY_ne : S_Y.Nonempty
    · refine h2 m hm hprime hcomp' hproj X Y hX hY hdisXY hWX hWY hSX_ne hSY_ne hT2_T0' hlt ?_
      dsimp only [n, T_XX, T_YY, S_XY, S_X, S_Y, weight] at hlt hbal' ⊢
      omega
    · have hSY_empty : S_Y = ∅ := not_nonempty_iff_eq_empty.mp hSY_ne
      have hSY_zero : weight n S_Y = 0 := by simp [weight, hSY_empty]
      refine h1 m hm hprime hcomp' hproj X Y hX hY hdisXY hWX hWY hSXY_ne hSY_empty hT2_T0' hlt ?_
      dsimp only [n, T_XX, T_YY, S_XY, S_X, S_Y, weight] at hlt hbal' hS_split' hSY_zero ⊢
      omega
  rcases lt_trichotomy (weight n T_AA) (weight n T_BB) with hlt | heq | hgt
  · exact hresolve A B hA hB hdis hWA hWB hSne hlt
  · refine ⟨S_A, filter_subset _ _, ?_⟩
    dsimp only [n, T_AA, T_BB, S, S_A, S_B, weight] at heq hbal hS_split ⊢
    omega
  · have hS_symm : ((range (m + 1)).filter (fun i =>
        (i ∈ B ∪ A ∧ n - i ∉ B ∪ A) ∨ (i ∉ B ∪ A ∧ n - i ∈ B ∪ A))) = S := by
      congr 1; ext i; simp [union_comm]
    have hSne' : ((range (m + 1)).filter (fun i =>
        (i ∈ B ∪ A ∧ n - i ∉ B ∪ A) ∨ (i ∉ B ∪ A ∧ n - i ∈ B ∪ A))).Nonempty := by
      rwa [hS_symm]
    obtain ⟨D, hD, hDsum⟩ := hresolve B A hB hA hdis.symm hWB hWA hSne' hgt
    rw [hS_symm] at hD hDsum
    exact ⟨D, hD, hDsum⟩

end OMA.R_oeis_a397501_R1_H2_R1_H2_R1_H2_R1
