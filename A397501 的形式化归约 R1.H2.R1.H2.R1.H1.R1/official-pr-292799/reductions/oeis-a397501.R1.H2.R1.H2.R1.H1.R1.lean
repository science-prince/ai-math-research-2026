import OMAReductions.R_oeis_a397501_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
Reduction of the four-quarter partition leaf (`oeis-a397501.R1.H2.R1.H2.R1.H1`).
Three disjoint quarter blocks `A, B, C` of row `n` leave a fourth disjoint
quarter block `D = row n \ (A ∪ B ∪ C)`, giving an exact partition of `row n`
into four equal-weight blocks. Because all four blocks sum to the entire row,
every digit projection has exact total `4 * t` and forces exact equality `= t`
on all four blocks under the sharp prime threshold `t < p` (half the threshold
required for two-block projections).

This yields:
1. Full 4-way endpoint-preserving Lucas compression on every odd prime-power
   divisor `p^e * b = n`.
2. Two unified 4-quarter joint digit projections (covering all `c ≥ 0` and
   `k ≥ 0`, including `n = p^a + 2` at `c = 0` and `n = 2*q^b + 1` at `k = 0`)
   that eliminate infinite families of rows unconditionally.
3. Symmetry normalization placing `0 ∈ A`, splitting cleanly into
   same-block endpoints (`0 ∈ A ∧ n ∈ A`, `H1`) and split-block endpoints
   (`0 ∈ A ∧ n ∈ B`, `H2`).
-/

open Finset Nat

namespace OMA.R_oeis_a397501_R1_H2_R1_H2_R1_H1_R1

/-! ## Basic definitions and 4-quarter partition structure -/

private abbrev row (n : ℕ) := range (n + 1)

private def weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

private def IsFourQuarters (n : ℕ) (A B C D : Finset ℕ) : Prop :=
  A ⊆ row n ∧ B ⊆ row n ∧ C ⊆ row n ∧ D ⊆ row n ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
  Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
  A ∪ B ∪ C ∪ D = row n ∧
  weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2) ∧
  weight n C = 2 ^ (n - 2) ∧ weight n D = 2 ^ (n - 2)

private def FourQuarters (n : ℕ) : Prop :=
  ∃ A B C D : Finset ℕ, IsFourQuarters n A B C D

private theorem four_quarters_of_three {n : ℕ} (hn : 2 ≤ n) {A B C : Finset ℕ}
    (hA : A ⊆ row n) (hB : B ⊆ row n) (hC : C ⊆ row n)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hWA : weight n A = 2 ^ (n - 2)) (hWB : weight n B = 2 ^ (n - 2))
    (hWC : weight n C = 2 ^ (n - 2)) :
    IsFourQuarters n A B C (row n \ (A ∪ B ∪ C)) := by
  let D := row n \ (A ∪ B ∪ C)
  have hABC : A ∪ B ∪ C ⊆ row n := union_subset (union_subset hA hB) hC
  have hD : D ⊆ row n := sdiff_subset
  have hAD : Disjoint A D := disjoint_left.mpr fun x hx hxD =>
    (mem_sdiff.mp hxD).2 (mem_union_left _ (mem_union_left _ hx))
  have hBD : Disjoint B D := disjoint_left.mpr fun x hx hxD =>
    (mem_sdiff.mp hxD).2 (mem_union_left _ (mem_union_right _ hx))
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hxD =>
    (mem_sdiff.mp hxD).2 (mem_union_right _ hx)
  have hunion : A ∪ B ∪ C ∪ D = row n := union_sdiff_of_subset hABC
  have hWD : weight n D = 2 ^ (n - 2) := by
    have hAB_C : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
    have hsumABC : weight n (A ∪ B ∪ C) = 3 * 2 ^ (n - 2) := by
      unfold weight
      rw [sum_union hAB_C, sum_union hAB]
      change weight n A + weight n B + weight n C = _
      omega
    have htot := sum_sdiff (f := n.choose) hABC
    change weight n D + weight n (A ∪ B ∪ C) = ∑ i ∈ row n, n.choose i at htot
    rw [Nat.sum_range_choose, hsumABC] at htot
    have hpow : (2 : ℕ) ^ n = 4 * 2 ^ (n - 2) := by
      nth_rw 1 [show n = (n - 2) + 2 by omega]
      rw [pow_add]
      ring
    omega
  exact ⟨hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, hunion, hWA, hWB, hWC, hWD⟩

private theorem four_quarters_perm_zero {n : ℕ} {A B C D : Finset ℕ}
    (h : IsFourQuarters n A B C D) :
    ∃ A' B' C' D' : Finset ℕ, IsFourQuarters n A' B' C' D' ∧ 0 ∈ A' := by
  have ⟨hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, hu, hWA, hWB, hWC, hWD⟩ := h
  have h0 : 0 ∈ A ∪ B ∪ C ∪ D := by rw [hu]; exact mem_range.mpr (Nat.succ_pos n)
  rcases mem_union.mp h0 with h0ABC | h0D
  · rcases mem_union.mp h0ABC with h0AB | h0C
    · rcases mem_union.mp h0AB with h0A | h0B
      · exact ⟨A, B, C, D, h, h0A⟩
      · refine ⟨B, A, C, D, ⟨hB, hA, hC, hD, hAB.symm, hBC, hBD, hAC, hAD, hCD, ?_, hWB, hWA, hWC, hWD⟩, h0B⟩
        simpa [union_comm, union_left_comm, union_assoc] using hu
    · refine ⟨C, A, B, D, ⟨hC, hA, hB, hD, hAC.symm, hBC.symm, hCD, hAB, hAD, hBD, ?_, hWC, hWA, hWB, hWD⟩, h0C⟩
      simpa [union_comm, union_left_comm, union_assoc] using hu
  · refine ⟨D, A, B, C, ⟨hD, hA, hB, hC, hAD.symm, hBD.symm, hCD.symm, hAB, hAC, hBC, ?_, hWD, hWA, hWB, hWC⟩, h0D⟩
    simpa [union_comm, union_left_comm, union_assoc] using hu

private theorem four_quarters_normalize {n : ℕ} {A B C D : Finset ℕ}
    (h : IsFourQuarters n A B C D) :
    (∃ A' B' C' D' : Finset ℕ, IsFourQuarters n A' B' C' D' ∧ 0 ∈ A' ∧ n ∈ A') ∨
    (∃ A' B' C' D' : Finset ℕ, IsFourQuarters n A' B' C' D' ∧ 0 ∈ A' ∧ n ∈ B') := by
  obtain ⟨A, B, C, D, h', h0A⟩ := four_quarters_perm_zero h
  have ⟨hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, hu, hWA, hWB, hWC, hWD⟩ := h'
  have hn : n ∈ A ∪ B ∪ C ∪ D := by rw [hu]; exact mem_range.mpr (Nat.lt_succ_self n)
  rcases mem_union.mp hn with hnABC | hnD
  · rcases mem_union.mp hnABC with hnAB | hnC
    · rcases mem_union.mp hnAB with hnA | hnB
      · exact Or.inl ⟨A, B, C, D, h', h0A, hnA⟩
      · exact Or.inr ⟨A, B, C, D, h', h0A, hnB⟩
    · refine Or.inr ⟨A, C, B, D, ⟨hA, hC, hB, hD, hAC, hAB, hAD, hBC.symm, hCD, hBD, ?_, hWA, hWC, hWB, hWD⟩, h0A, hnC⟩
      simpa [union_comm, union_left_comm, union_assoc] using hu
  · refine Or.inr ⟨A, D, B, C, ⟨hA, hD, hB, hC, hAD, hAB, hAC, hBD.symm, hCD.symm, hBC, ?_, hWA, hWD, hWB, hWC⟩, h0A, hnD⟩
    simpa [union_comm, union_left_comm, union_assoc] using hu

/-! ## Endpoint-preserving 4-way Lucas compression -/

private theorem choose_modEq_compressed {p : ℕ} (hp : p.Prime) (b e i : ℕ) :
    (p ^ e * b).choose i ≡ (if p ^ e ∣ i then b.choose (i / p ^ e) else 0) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing i with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p * (p ^ e * b)) (k := i)
    have hmod : (p * (p ^ e * b)) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    rw [hmod, Nat.mul_div_cancel_left _ hp.pos] at h
    rw [pow_succ', mul_assoc]
    by_cases hd : p ∣ i
    · have hd' : p * p ^ e ∣ i ↔ p ^ e ∣ i / p := (Nat.dvd_div_iff_mul_dvd hd).symm
      have hx : (p * (p ^ e * b)).choose i ≡ (p ^ e * b).choose (i / p) [MOD p] := by
        simpa only [Nat.mod_eq_zero_of_dvd hd, Nat.choose_zero_right, one_mul] using h
      apply hx.trans
      simpa only [Nat.div_div_eq_div_mul, ← hd'] using ih (i / p)
    · have hz : 0 < i % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      have hv : ¬ p * p ^ e ∣ i := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
      rw [if_neg hv]
      simpa only [Nat.choose_eq_zero_of_lt hz, zero_mul] using h

private def compressed (p e b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (row b).filter (fun j => p ^ e * j ∈ A)

private theorem weight_compressed {p : ℕ} (hp : p.Prime) (e b : ℕ) {A : Finset ℕ}
    (hA : A ⊆ row (p ^ e * b)) : weight (p ^ e * b) A ≡ weight b (compressed p e b A) [MOD p] := by
  have hpos : 0 < p ^ e := pow_pos hp.pos _
  have heq : (A.filter (fun i => p ^ e ∣ i)) = (compressed p e b A).image (fun j => p ^ e * j) := by
    ext i
    simp only [mem_filter, mem_image, compressed, mem_range]
    constructor
    · rintro ⟨hi, k, rfl⟩
      have hle : p ^ e * k ≤ p ^ e * b := Nat.lt_succ_iff.mp (mem_range.mp (hA hi))
      exact ⟨k, ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle hpos), hi⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hka⟩, rfl⟩
      exact ⟨hka, dvd_mul_right _ _⟩
  unfold weight
  have hf := Nat.ModEq.sum (s := A) (fun i _ => choose_modEq_compressed hp b e i)
  rw [← Finset.sum_filter, heq, Finset.sum_image] at hf
  · simpa only [Nat.mul_div_cancel_left _ hpos] using hf
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hpos hxy

private theorem quarter_power_modEq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (e k : ℕ) :
    (2 : ℕ) ^ (p ^ e * (k + 2) - 2) ≡ 2 ^ k [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  push_cast
  have hn : 2 ≤ p ^ e * (k + 2) := by
    have hp_pos : 0 < p ^ e := pow_pos hp.pos _
    nlinarith
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  apply mul_right_cancel₀ (pow_ne_zero 2 h2)
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hn, pow_mul, ZMod.pow_card_pow]

private theorem compressed_interior {p e b : ℕ} {S : Finset ℕ} (hpow : 0 < p ^ e)
    (hS : S ⊆ Ioo 0 (p ^ e * b)) : compressed p e b S ⊆ Ioo 0 b :=
  fun j hj =>
    let h := mem_Ioo.mp (hS (mem_filter.mp hj).2)
    mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => by simpa [h0] using h.1),
      (Nat.mul_lt_mul_left hpow).mp h.2⟩

private theorem compressed_disjoint {p e b : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) :
    Disjoint (compressed p e b A) (compressed p e b B) :=
  disjoint_left.mpr (fun _ hj hk =>
    disjoint_left.mp hd (mem_filter.mp hj).2 (mem_filter.mp hk).2)

private theorem zero_mem_compressed {p e b : ℕ} {S : Finset ℕ} (h0 : 0 ∈ S) :
    0 ∈ compressed p e b S :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos b), by simpa using h0⟩

private theorem top_mem_compressed {p e b : ℕ} {S : Finset ℕ} (htop : p ^ e * b ∈ S) :
    b ∈ compressed p e b S :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self b), htop⟩

private theorem subset_Ioo_of_notMem_ends {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ row n) (h0 : 0 ∉ S) (hn : n ∉ S) : S ⊆ Ioo 0 n := by
  intro i hi
  have hi' := mem_range.mp (hS hi)
  have hne0 : i ≠ 0 := fun h => h0 (h ▸ hi)
  have hnen : i ≠ n := fun h => hn (h ▸ hi)
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private theorem compress_quarter_weight {p b e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    {S : Finset ℕ} (hS : S ⊆ row (p ^ e * b)) (hWS : weight (p ^ e * b) S = 2 ^ (p ^ e * b - 2)) :
    weight b (compressed p e b S) ≡ 2 ^ (b - 2) [MOD p] := by
  have hpow := quarter_power_modEq hp hp2 e (b - 2)
  rw [Nat.sub_add_cancel hb] at hpow
  exact (weight_compressed hp e b hS).symm.trans (hWS.symm ▸ hpow)

/-! ## Sharp four-block exactness and folded counts -/

private theorem same_target_of_four {p x₁ x₂ x₃ x₄ t : ℕ} (ht : t < p)
    (h₁ : x₁ ≡ t [MOD p]) (h₂ : x₂ ≡ t [MOD p])
    (h₃ : x₃ ≡ t [MOD p]) (h₄ : x₄ ≡ t [MOD p])
    (hsum : x₁ + x₂ + x₃ + x₄ = 4 * t) :
    x₁ = t ∧ x₂ = t ∧ x₃ = t ∧ x₄ = t := by
  have ge_t {x : ℕ} (hx : x ≡ t [MOD p]) : t ≤ x := by
    have hrem : x % p = t := (show x % p = t % p from hx).trans (Nat.mod_eq_of_lt ht)
    have hdiv := Nat.mod_add_div x p
    omega
  have := ge_t h₁
  have := ge_t h₂
  have := ge_t h₃
  have := ge_t h₄
  omega

private theorem sum_four_partition {n : ℕ} {A B C D : Finset ℕ}
    (h : IsFourQuarters n A B C D) (f : ℕ → ℕ) :
    (∑ i ∈ A, f i) + (∑ i ∈ B, f i) + (∑ i ∈ C, f i) + (∑ i ∈ D, f i) = ∑ i ∈ row n, f i := by
  have ⟨_, _, _, _, hAB, hAC, hAD, hBC, hBD, hCD, hu, _, _, _, _⟩ := h
  have hAB_C : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABC_D : Disjoint (A ∪ B ∪ C) D := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  rw [← hu, sum_union hABC_D, sum_union hAB_C, sum_union hAB]

private def foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ S then 1 else 0) + (if n - i ∈ S then 1 else 0)

private theorem folded_count_sum_four {n : ℕ} {A B C D : Finset ℕ}
    (h : IsFourQuarters n A B C D) {i : ℕ} (hi : i ≤ n) :
    foldedCount n A i + foldedCount n B i + foldedCount n C i + foldedCount n D i = 2 := by
  have ⟨_, _, _, _, hAB, hAC, hAD, hBC, hBD, hCD, hu, _, _, _, _⟩ := h
  have one_of (j : ℕ) (hj : j ≤ n) :
      (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) +
      (if j ∈ C then 1 else 0) + (if j ∈ D then 1 else 0) = 1 := by
    have hmem : j ∈ A ∪ B ∪ C ∪ D := by rw [hu]; exact mem_range.mpr (by omega)
    rcases mem_union.mp hmem with hABC | hD'
    · rcases mem_union.mp hABC with hAB' | hC'
      · rcases mem_union.mp hAB' with hA' | hB'
        · simp [hA', disjoint_left.mp hAB hA', disjoint_left.mp hAC hA', disjoint_left.mp hAD hA']
        · simp [hB', disjoint_right.mp hAB hB', disjoint_left.mp hBC hB', disjoint_left.mp hBD hB']
      · simp [hC', disjoint_right.mp hAC hC', disjoint_right.mp hBC hC', disjoint_left.mp hCD hC']
    · simp [hD', disjoint_right.mp hAD hD', disjoint_right.mp hBD hD', disjoint_right.mp hCD hD']
  have h1 := one_of i hi
  have h2 := one_of (n - i) (by omega)
  unfold foldedCount
  omega

private theorem weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 * m + 2)) :
    weight (2 * m + 1) S =
      ∑ i ∈ range (m + 1), foldedCount (2 * m + 1) S i * (2 * m + 1).choose i := by
  let n := 2 * m + 1
  have hlo : S.filter (fun i => i ≤ m) = (range (m + 1)).filter (fun i => i ∈ S) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun ⟨h, hm⟩ => ⟨Nat.lt_succ_of_le hm, h⟩,
      fun ⟨hm, h⟩ => ⟨h, Nat.le_of_lt_succ hm⟩⟩
  have hhi : S.filter (fun i => ¬ i ≤ m) =
      ((range (m + 1)).filter (fun i => n - i ∈ S)).image (fun i => n - i) := by
    ext i
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hi, him⟩
      have hn : i ≤ n := by have := mem_range.mp (hS hi); dsimp [n]; omega
      have hrefl : n - (n - i) = i := by omega
      exact ⟨n - i, ⟨by dsimp [n] at *; omega, by rwa [hrefl]⟩, hrefl⟩
    · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
      exact ⟨hmem, by dsimp [n]; omega⟩
  have hfold : ∑ i ∈ (range (m + 1)).filter (fun i => n - i ∈ S), n.choose (n - i) =
      ∑ i ∈ (range (m + 1)).filter (fun i => n - i ∈ S), n.choose i :=
    sum_congr rfl (fun i hi => Nat.choose_symm (by
      have := mem_range.mp (mem_filter.mp hi).1
      dsimp [n]
      omega))
  have hinj : Set.InjOn (fun i => n - i) ((range (m + 1)).filter (fun i => n - i ∈ S)) := by
    intro i hi j hj h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change n - i = n - j at h
    dsimp [n] at *
    omega
  change (∑ j ∈ S, n.choose j) = _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m), hlo, hhi,
    sum_image hinj, hfold, sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by simp [n, foldedCount, add_mul, ite_mul])

private theorem weight_modEq_folded {m p : ℕ} {A : Finset ℕ} (hA : A ⊆ range (2 * m + 2))
    (w : ℕ → ℕ) (h : ∀ i < m + 1, (2 * m + 1).choose i ≡ w i [MOD p]) :
    weight (2 * m + 1) A ≡ ∑ i ∈ range (m + 1), foldedCount (2 * m + 1) A i * w i [MOD p] := by
  rw [weight_eq_folded hA]
  exact Nat.ModEq.sum (fun i hi => (h i (mem_range.mp hi)).mul_left _)

/-! ## Lucas digit projections -/

private theorem div_mod_digit (n : ℕ) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    n / k % p = (n % (k * p)) / k := by
  have hlt : (n % (k * p)) / k < p := (Nat.div_lt_iff_lt_mul hk).mpr
    (by simpa only [mul_comm p k] using Nat.mod_lt n (Nat.mul_pos hk hp))
  have heq : n / k = (n % (k * p)) / k + p * (n / (k * p)) := by
    nth_rw 1 [← Nat.mod_add_div n (k * p)]
    rw [mul_assoc, Nat.add_mul_div_left _ _ hk]
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem lower_digit_at_mod_pow {p : ℕ} (hp : 0 < p) {j a : ℕ} (hj : j < a) (n : ℕ) :
    (n % p ^ a) / p ^ j % p = n / p ^ j % p := by
  rw [div_mod_digit _ (pow_pos hp j) hp, div_mod_digit _ (pow_pos hp j) hp,
    ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.succ_le_of_lt hj))]

private theorem choose_modEq_split_pow {p : ℕ} (hp : p.Prime) (a n i : ℕ) :
    n.choose i ≡ (n % p ^ a).choose (i % p ^ a) *
      (n / p ^ a).choose (i / p ^ a) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hhi : n.choose i ≡ (n / p ^ a).choose (i / p ^ a) *
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    exact_mod_cast Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := n) (k := i) a
  have hlo := Choose.choose_modEq_prod_range_choose_nat (p := p)
    (Nat.mod_lt n (pow_pos hp.pos a)) (Nat.mod_lt i (pow_pos hp.pos a))
  have hprod : (∏ j ∈ range a, (((n % p ^ a) / p ^ j) % p).choose (((i % p ^ a) / p ^ j) % p)) =
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) :=
    prod_congr rfl (fun _ hj => by
      rw [lower_digit_at_mod_pow hp.pos (mem_range.mp hj),
        lower_digit_at_mod_pow hp.pos (mem_range.mp hj)])
  rw [hprod] at hlo
  rw [mul_comm]
  exact hhi.trans (hlo.symm.mul_left _)

private theorem choose_modEq_affine {p : ℕ} (hp : p.Prime) (a c r i : ℕ) (hr : r < p ^ a) :
    (p ^ a * c + r).choose i ≡ r.choose (i % p ^ a) * c.choose (i / p ^ a) [MOD p] := by
  have h := choose_modEq_split_pow hp a (p ^ a * c + r) i
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (pow_pos hp.pos _),
    Nat.div_eq_of_lt hr, Nat.add_zero] at h
  exact h

private def digitProjection (Q K r i : ℕ) : ℕ :=
  r.choose (i % Q) * K.choose (i / Q)

private abbrev digitWeight (Q K : ℕ) : ℕ → ℕ := digitProjection Q K 1

private theorem digits_of_pair {Q j d : ℕ} (hQ : 0 < Q) (hd : d < Q) :
    (Q * j + d) % Q = d ∧ (Q * j + d) / Q = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero]
  exact ⟨rfl, rfl⟩

private theorem sum_digit_projection {Q K r : ℕ} (hQ : r < Q) :
    ∑ i ∈ range (Q * K + r + 1), digitProjection Q K r i = 2 ^ (K + r) := by
  let S := (range (K + 1)) ×ˢ (range (r + 1))
  let g : ℕ × ℕ → ℕ := fun x => Q * x.1 + x.2
  have hQ0 : 0 < Q := by omega
  have hd (x : ℕ × ℕ) (hx : x ∈ S) : x.2 < Q := by
    have h := mem_range.mp (mem_product.mp hx).2
    omega
  have hIJ {i : ℕ} (hi : i < Q * K + r + 1) : i / Q < K + 1 := by
    apply (Nat.div_lt_iff_lt_mul hQ0).mpr
    rw [Nat.add_mul, one_mul, mul_comm K Q]
    omega
  have heq : (range (Q * K + r + 1)).filter (fun i => i % Q < r + 1) = S.image g := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi, him⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨(i / Q, i % Q), mem_product.mpr
        ⟨mem_range.mpr (hIJ (mem_range.mp hi)), mem_range.mpr him⟩,
        by simpa only [g, add_comm] using Nat.mod_add_div i Q⟩
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨hxj, hxd⟩ := mem_product.mp hx
      have hxj' := Nat.le_of_lt_succ (mem_range.mp hxj)
      have hxd' := mem_range.mp hxd
      have hmul := Nat.mul_le_mul_left Q hxj'
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; omega),
        (digits_of_pair (j := x.1) hQ0 (hd x hx)).1.symm ▸ hxd'⟩
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    have hx' := digits_of_pair (j := x.1) hQ0 (hd x hx)
    have hy' := digits_of_pair (j := y.1) hQ0 (hd y hy)
    exact Prod.ext (hx'.2.symm.trans ((congrArg (· / Q) hxy).trans hy'.2))
      (hx'.1.symm.trans ((congrArg (· % Q) hxy).trans hy'.1))
  have hfilter : ∑ i ∈ (range (Q * K + r + 1)).filter (fun i => i % Q < r + 1), digitProjection Q K r i =
      ∑ i ∈ range (Q * K + r + 1), digitProjection Q K r i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : r < i % Q := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hi, by omega⟩)
    simp [digitProjection, Nat.choose_eq_zero_of_lt hh]
  rw [← hfilter, heq, sum_image hinj]
  have hterm : ∑ x ∈ S, digitProjection Q K r (g x) =
      ∑ x ∈ S, K.choose x.1 * r.choose x.2 :=
    sum_congr rfl (fun x hx => by
      have h := digits_of_pair (j := x.1) hQ0 (hd x hx)
      simp [g, digitProjection, h.1, h.2, mul_comm])
  rw [hterm]
  unfold S
  simp only [sum_product, ← mul_sum, Nat.sum_range_choose, ← sum_mul, pow_add]

/-! ## Offset-2 exactness on all four blocks (`n = p^a * ell^c + 2`, `p > 2^(ell^c)`) -/

private def leftMassFull (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + f 2

private theorem projection_mod_upper_prime_full {P ell c i : ℕ}
    (hP : 2 < P) (hell : ell.Prime) (hi : i ∈ range (P * ell ^ c + 3)) :
    digitProjection P (ell ^ c) 2 i ≡
      ((if i = 0 then 1 else 0) + (if i = P * ell ^ c + 2 then 1 else 0)) +
      2 * ((if i = 1 then 1 else 0) + (if i = P * ell ^ c + 1 then 1 else 0)) +
      ((if i = 2 then 1 else 0) + (if i = P * ell ^ c then 1 else 0)) [MOD ell] := by
  let C := ell ^ c
  change digitProjection P C 2 i ≡
    ((if i = 0 then 1 else 0) + (if i = P * C + 2 then 1 else 0)) +
    2 * ((if i = 1 then 1 else 0) + (if i = P * C + 1 then 1 else 0)) +
    ((if i = 2 then 1 else 0) + (if i = P * C then 1 else 0)) [MOD ell]
  have hP0 : 0 < P := by omega
  have hC : 0 < C := pow_pos hell.pos _
  have hPC : P ≤ P * C := Nat.le_mul_of_pos_right _ hC
  have hI : i < P * C + 3 := mem_range.mp hi
  have heq := Nat.mod_add_div i P
  have rem0 : P * C % P = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have div0 : P * C / P = C := Nat.mul_div_cancel_left _ hP0
  have rem1 : (P * C + 1) % P = 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < P)]
  have div1 : (P * C + 1) / P = C := by
    rw [Nat.mul_add_div hP0, Nat.div_eq_of_lt (by omega : 1 < P), add_zero]
  have rem2 : (P * C + 2) % P = 2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hP]
  have div2 : (P * C + 2) / P = C := by
    rw [Nat.mul_add_div hP0, Nat.div_eq_of_lt hP, add_zero]
  by_cases h0 : i / P = 0
  · have hir : i % P = i := by simpa only [h0, mul_zero, add_zero] using heq
    have hil : i < P := by rw [← hir]; exact Nat.mod_lt _ hP0
    have hpc0 : i ≠ P * C := by omega
    have hpc1 : i ≠ P * C + 1 := by omega
    have hpc2 : i ≠ P * C + 2 := by omega
    simp only [digitProjection, hir, h0, choose_zero_right, mul_one,
      if_neg hpc0, if_neg hpc1, if_neg hpc2, add_zero]
    by_cases hi0 : i = 0
    · simp [hi0, Nat.ModEq]
    by_cases hi1 : i = 1
    · simp [hi1, Nat.ModEq]
    by_cases hi2 : i = 2
    · simp [hi2, Nat.ModEq]
    have hz : 2 < i := by omega
    simp [hi0, hi1, hi2, Nat.ModEq, Nat.choose_eq_zero_of_lt hz]
  by_cases htop : i / P = C
  · rw [htop] at heq
    have hcases : i = P * C ∨ i = P * C + 1 ∨ i = P * C + 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hz0 : P * C ≠ 0 := by omega
      have hz1 : P * C ≠ 1 := by omega
      have hz2 : P * C ≠ 2 := by omega
      simp [digitProjection, rem0, div0, hz0, hz1, hz2, Nat.ModEq]
    · have hz2 : P * C + 1 ≠ 2 := by omega
      simp [digitProjection, rem1, div1, hz2, hP0.ne', hC.ne', Nat.ModEq]
    · simp [digitProjection, rem2, div2, hP0.ne', hC.ne', Nat.ModEq]
  have hi0 : i ≠ 0 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt hP0)
  have hi1 : i ≠ 1 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt (by omega : 1 < P))
  have hi2 : i ≠ 2 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt hP)
  have hiC : i ≠ P * C := fun h => htop (h.symm ▸ div0)
  have hiC1 : i ≠ P * C + 1 := fun h => htop (h.symm ▸ div1)
  have hiC2 : i ≠ P * C + 2 := fun h => htop (h.symm ▸ div2)
  simp only [hi0, hi1, hi2, hiC, hiC1, hiC2, if_false, add_zero, mul_zero,
    Nat.modEq_zero_iff_dvd, digitProjection]
  exact dvd_mul_of_dvd_right (hell.dvd_choose_pow h0 htop) _

private theorem sum_projection_mod_upper_prime_full {P ell c : ℕ} (hP : 2 < P)
    (hell : ell.Prime) {A : Finset ℕ} (hA : A ⊆ row (P * ell ^ c + 2)) :
    (∑ i ∈ A, digitProjection P (ell ^ c) 2 i) ≡
      leftMassFull (foldedCount (P * ell ^ c + 2) A) [MOD ell] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => projection_mod_upper_prime_full hP hell (hA hi))
  have h1 : P * ell ^ c + 2 - 1 = P * ell ^ c + 1 := by omega
  have h2 : P * ell ^ c + 2 - 2 = P * ell ^ c := by omega
  simpa only [leftMassFull, foldedCount, Nat.sub_zero, h1, h2, sum_add_distrib, ← mul_sum,
    sum_ite_eq'] using h

/-- For `n = p^a * ell^c + 2` with `p > 2^(ell^c)` (including `c = 0`, `p ≥ 3`),
all four blocks of a 4-quarter partition have `leftMassFull = 2` exactly. -/
private theorem four_left_mass_exact {p ell a c : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell2 : 2 < ell) (ha : 0 < a)
    (hpBig : 2 ^ (ell ^ c) < p) {A B C D : Finset ℕ}
    (hQ : IsFourQuarters (p ^ a * ell ^ c + 2) A B C D) :
    leftMassFull (foldedCount (p ^ a * ell ^ c + 2) A) = 2 ∧
    leftMassFull (foldedCount (p ^ a * ell ^ c + 2) B) = 2 ∧
    leftMassFull (foldedCount (p ^ a * ell ^ c + 2) C) = 2 ∧
    leftMassFull (foldedCount (p ^ a * ell ^ c + 2) D) = 2 := by
  let P := p ^ a
  let E := ell ^ c
  let n := P * E + 2
  let t : ℕ := 2 ^ E
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact ell.Prime := ⟨hell⟩
  have hE : 0 < E := pow_pos hell.pos _
  have ht : 2 ≤ t := Nat.le_pow hE
  have hp2 : 2 < p := by
    change t < p at hpBig
    omega
  have hP : 2 < P := lt_of_lt_of_le hp2 (Nat.le_pow ha)
  have hpTarget : (2 : ℕ) ^ (n - 2) ≡ t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n - 2 = P * E by dsimp only [n]; omega]
    dsimp only [t]
    push_cast
    rw [pow_mul, show (2 : ZMod p) ^ P = 2 from ZMod.pow_card_pow _]
  have hproj {S : Finset ℕ} (hWt : weight n S = 2 ^ (n - 2)) :
      (∑ i ∈ S, digitProjection P E 2 i) ≡ t [MOD p] := by
    have h := Nat.ModEq.sum (s := S) (fun i _ => choose_modEq_affine hp a E 2 i hP)
    change weight n S ≡ ∑ i ∈ S, digitProjection P E 2 i [MOD p] at h
    rw [hWt] at h
    exact h.symm.trans hpTarget
  have hsum := sum_four_partition hQ (digitProjection P E 2)
  have htot : ∑ i ∈ row n, digitProjection P E 2 i = 4 * t := by
    have h := sum_digit_projection (K := E) (r := 2) hP
    have hPow : (2 : ℕ) ^ (E + 2) = 4 * t := by
      dsimp only [t]; rw [pow_add]; norm_num; rw [mul_comm]
    rw [hPow] at h
    exact h
  rw [htot] at hsum
  have ⟨hA, hB, hC, hD, _, _, _, _, _, _, _, hWA, hWB, hWC, hWD⟩ := hQ
  obtain ⟨hdA, hdB, hdC, hdD⟩ := same_target_of_four hpBig
    (hproj hWA) (hproj hWB) (hproj hWC) (hproj hWD) hsum
  have hModEll : t ≡ 2 [MOD ell] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ ell).mp
    dsimp only [t]
    push_cast
    exact ZMod.pow_card_pow (2 : ZMod ell)
  have hlA : leftMassFull (foldedCount n A) ≡ 2 [MOD ell] :=
    (sum_projection_mod_upper_prime_full (c := c) hP hell hA).symm.trans (by rw [hdA]; exact hModEll)
  have hlB : leftMassFull (foldedCount n B) ≡ 2 [MOD ell] :=
    (sum_projection_mod_upper_prime_full (c := c) hP hell hB).symm.trans (by rw [hdB]; exact hModEll)
  have hlC : leftMassFull (foldedCount n C) ≡ 2 [MOD ell] :=
    (sum_projection_mod_upper_prime_full (c := c) hP hell hC).symm.trans (by rw [hdC]; exact hModEll)
  have hlD : leftMassFull (foldedCount n D) ≡ 2 [MOD ell] :=
    (sum_projection_mod_upper_prime_full (c := c) hP hell hD).symm.trans (by rw [hdD]; exact hModEll)
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have h0 := folded_count_sum_four hQ (by omega : 0 ≤ n)
  have h1 := folded_count_sum_four hQ (by omega : 1 ≤ n)
  have h2 := folded_count_sum_four hQ hn2
  have hlsum : leftMassFull (foldedCount n A) + leftMassFull (foldedCount n B) +
      leftMassFull (foldedCount n C) + leftMassFull (foldedCount n D) = 4 * 2 := by
    unfold leftMassFull
    dsimp only [n, P, E]
    omega
  exact same_target_of_four hell2 hlA hlB hlC hlD hlsum

/-! ## Unified 4-quarter joint projection 1: offset-2 + binary upper digit -/

private theorem digit_weight_parity_full {Q k i : ℕ} (hQ : 1 < Q)
    (hi : i ∈ range (Q * 2 ^ (k + 1) + 2)) :
    digitWeight Q (2 ^ (k + 1)) i ≡
      ((if i = 0 then 1 else 0) + (if i = Q * 2 ^ (k + 1) + 1 then 1 else 0)) +
      ((if i = 1 then 1 else 0) + (if i = Q * 2 ^ (k + 1) then 1 else 0)) [MOD 2] := by
  let K : ℕ := 2 ^ (k + 1)
  change digitWeight Q K i ≡
    ((if i = 0 then 1 else 0) + (if i = Q * K + 1 then 1 else 0)) +
    ((if i = 1 then 1 else 0) + (if i = Q * K then 1 else 0)) [MOD 2]
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have hQ0 : Q ≠ 0 := by omega
  have hK0 : K ≠ 0 := by omega
  have hQK : 1 < Q * K := by
    have h := Nat.mul_le_mul (show 2 ≤ Q by omega) (show 1 ≤ K by omega)
    omega
  have hI : i < Q * K + 2 := mem_range.mp hi
  by_cases h0 : i = 0
  · subst i
    simp [digitProjection, hQ0, hK0, Nat.ModEq]
  by_cases h1 : i = 1
  · subst i
    simp [digitProjection, Nat.mod_eq_of_lt hQ, Nat.div_eq_of_lt hQ,
      Nat.ne_of_lt hQK, hQ0, hK0, Nat.ModEq]
  by_cases hl : i = Q * K
  · have hp := digits_of_pair (j := K) (d := 0) (show 0 < Q by omega) (by omega)
    simp only [add_zero] at hp
    simp [hl, digitProjection, hp.1, hp.2, ne_of_gt hQK, hQ0, hK0, Nat.ModEq]
  by_cases ht : i = Q * K + 1
  · have hp := digits_of_pair (j := K) (d := 1) (show 0 < Q by omega) hQ
    simp [ht, digitProjection, hp.1, hp.2, hQ0, hK0, Nat.ModEq]
  have hr : ((if i = 0 then 1 else 0) + (if i = Q * K + 1 then 1 else 0)) +
      ((if i = 1 then 1 else 0) + (if i = Q * K then 1 else 0)) = 0 := by
    simp [h0, h1, hl, ht]
  rw [hr, Nat.modEq_zero_iff_dvd]
  by_cases hs : i % Q < 2
  · have heq := Nat.mod_add_div i Q
    have hnz : i / Q ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at heq
      omega
    have hneq : i / Q ≠ K := by
      intro h
      rw [h] at heq
      omega
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_choose_pow hnz hneq) _
  · have hz : (1 : ℕ).choose (i % Q) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [digitProjection, hz]

private theorem sum_digit_weight_parity_full {Q k : ℕ} (hQ : 1 < Q) {A : Finset ℕ}
    (hA : A ⊆ row (Q * 2 ^ (k + 1) + 1)) :
    (∑ i ∈ A, digitWeight Q (2 ^ (k + 1)) i) ≡
      foldedCount (Q * 2 ^ (k + 1) + 1) A 0 +
      foldedCount (Q * 2 ^ (k + 1) + 1) A 1 [MOD 2] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => digit_weight_parity_full hQ (hA hi))
  simpa [foldedCount, sum_add_distrib, sum_ite_eq'] using h

private theorem four_pair_even_binary_upper_digit {q b k : ℕ}
    (hq : q.Prime) (hb : 0 < b) (hqBig : 2 ^ (2 ^ (k + 1) - 1) < q)
    {A B C D : Finset ℕ} (hQ : IsFourQuarters (q ^ b * 2 ^ (k + 1) + 1) A B C D) :
    2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) A 0 + foldedCount (q ^ b * 2 ^ (k + 1) + 1) A 1) ∧
    2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) B 0 + foldedCount (q ^ b * 2 ^ (k + 1) + 1) B 1) ∧
    2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) C 0 + foldedCount (q ^ b * 2 ^ (k + 1) + 1) C 1) ∧
    2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) D 0 + foldedCount (q ^ b * 2 ^ (k + 1) + 1) D 1) := by
  let Q := q ^ b
  let K : ℕ := 2 ^ (k + 1)
  let n := Q * K + 1
  let t : ℕ := 2 ^ (K - 1)
  let _ : Fact q.Prime := ⟨hq⟩
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have ht : 2 ≤ t := Nat.le_pow (show 0 < K - 1 by omega)
  have hq2 : 2 < q := by
    change t < q at hqBig
    omega
  have hQgt1 : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hQK : 0 < Q * K := Nat.mul_pos (by omega) (by omega)
  have hcard : (2 : ZMod q) ^ Q = 2 := ZMod.pow_card_pow _
  have htMod : (2 : ℕ) ^ (n - 2) ≡ t [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    have h2 : (2 : ZMod q) ≠ 0 := fun h =>
      (not_le_of_gt hq2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 q).mp h))
    apply mul_right_cancel₀ h2
    dsimp only [t]
    push_cast
    rw [show n - 2 = Q * K - 1 by dsimp [n]; omega,
      ← pow_succ, ← pow_succ, Nat.sub_add_cancel hQK,
      Nat.sub_add_cancel (by omega : 1 ≤ K), pow_mul, hcard]
  have hproj {S : Finset ℕ} (hWt : weight n S = 2 ^ (n - 2)) :
      (∑ i ∈ S, digitWeight Q K i) ≡ t [MOD q] := by
    have h := Nat.ModEq.sum (s := S) (fun i _ => choose_modEq_affine hq b K 1 i hQgt1)
    change weight n S ≡ ∑ i ∈ S, digitWeight Q K i [MOD q] at h
    rw [hWt] at h
    exact h.symm.trans htMod
  have hsum := sum_four_partition hQ (digitWeight Q K)
  have htot : ∑ i ∈ row n, digitWeight Q K i = 4 * t := by
    have h := sum_digit_projection (K := K) (r := 1) hQgt1
    have hPow : (2 : ℕ) ^ (K + 1) = 4 * t := by
      dsimp only [t]
      rw [show K + 1 = (K - 1) + 2 by omega, pow_add]
      ring
    rw [hPow] at h
    exact h
  rw [htot] at hsum
  have ⟨hA, hB, hC, hD, _, _, _, _, _, _, _, hWA, hWB, hWC, hWD⟩ := hQ
  obtain ⟨hdA, hdB, hdC, hdD⟩ := same_target_of_four hqBig
    (hproj hWA) (hproj hWB) (hproj hWC) (hproj hWD) hsum
  have even_t : t ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have of_eq {S : Finset ℕ} (hS : S ⊆ row n) (he : ∑ i ∈ S, digitWeight Q K i = t) :
      2 ∣ (foldedCount n S 0 + foldedCount n S 1) := by
    have hm := sum_digit_weight_parity_full (k := k) hQgt1 hS
    change (∑ i ∈ S, digitWeight Q K i) ≡ foldedCount n S 0 + foldedCount n S 1 [MOD 2] at hm
    rw [he] at hm
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans even_t)
  exact ⟨of_eq hA hdA, of_eq hB hdB, of_eq hC hdC, of_eq hD hdD⟩

private theorem no_four_quarters_offset2_binary {p q ell a b c k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (ha : 0 < a) (hb : 0 < b)
    (hpBig : 2 ^ (ell ^ c) < p) (hqBig : 2 ^ (2 ^ (k + 1) - 1) < q)
    (hLink : p ^ a * ell ^ c + 2 = q ^ b * 2 ^ (k + 1) + 1) :
    ¬ FourQuarters (p ^ a * ell ^ c + 2) := by
  rintro ⟨A, B, C, D, hQ⟩
  obtain ⟨hlA, hlB, hlC, hlD⟩ := four_left_mass_exact hp hell hell2 ha hpBig hQ
  obtain ⟨heA, heB, heC, heD⟩ := four_pair_even_binary_upper_digit hq hb hqBig
    (by rwa [← hLink] : IsFourQuarters (q ^ b * 2 ^ (k + 1) + 1) A B C D)
  rw [← hLink] at heA heB heC heD
  have force_zero {x₀ x₁ x₂ : ℕ} (hl : x₀ + 2 * x₁ + x₂ = 2) (he : 2 ∣ x₀ + x₁) : x₁ = 0 := by
    obtain ⟨u, hu⟩ := he
    omega
  have hzA := force_zero hlA heA
  have hzB := force_zero hlB heB
  have hzC := force_zero hlC heC
  have hzD := force_zero hlD heD
  have h1 := folded_count_sum_four hQ (by omega : 1 ≤ p ^ a * ell ^ c + 2)
  omega

/-! ## Unified 4-quarter joint projection 2: offset-2 + `2*q^b + 3` -/

private theorem sum_choose_truncate {N k : ℕ} (h : k + 1 ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ range N, f i * k.choose i = ∑ i ∈ range (k + 1), f i * k.choose i := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hn
  have hi : k < i := by simpa [mem_range] using hn
  rw [Nat.choose_eq_zero_of_lt hi, mul_zero]

private def coeffRight (Q i : ℕ) : ℕ :=
  if i < Q then (3 : ℕ).choose i else 2 * (3 : ℕ).choose (i - Q)

private def rightMassFull (Q : ℕ) (f : ℕ → ℕ) : ℕ :=
  f 0 + 3 * f 1 + 3 * f 2 + f 3 + 2 * f Q + 6 * f (Q + 1)

private theorem mod_right {q b Q i : ℕ} (hq : q.Prime) (hQ : q ^ b = Q)
    (hbig : 3 < Q) (hi : i < Q + 2) :
    (2 * Q + 3).choose i ≡ coeffRight Q i [MOD q] := by
  have h := choose_modEq_affine hq b 2 3 i (by omega : 3 < q ^ b)
  rw [hQ, mul_comm Q 2] at h
  by_cases hil : i < Q
  · simpa only [coeffRight, if_pos hil, Nat.mod_eq_of_lt hil,
      Nat.div_eq_of_lt hil, Nat.choose_zero_right, mul_one] using h
  · have hilt : i - Q < Q := by omega
    have hi' : Q * 1 + (i - Q) = i := by omega
    have hr : i % Q = i - Q := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
    have hd : i / Q = 1 := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_div (by omega : 0 < Q), Nat.div_eq_of_lt hilt, Nat.add_zero]
    simpa only [coeffRight, if_neg hil, hr, hd, Nat.choose_one_right, mul_comm 2] using h

private theorem sum_mass_right_full {Q : ℕ} (hQ : 3 < Q) (f : ℕ → ℕ) :
    ∑ i ∈ range (Q + 2), f i * coeffRight Q i = rightMassFull Q f := by
  rw [sum_range_add]
  have hlo : ∑ i ∈ range Q, f i * coeffRight Q i = ∑ i ∈ range 4, f i * (3 : ℕ).choose i :=
    (sum_congr rfl (fun i hi => by simp [coeffRight, mem_range.mp hi])).trans
      (sum_choose_truncate (by omega : 3 + 1 ≤ Q) _)
  rw [hlo]
  norm_num [coeffRight, sum_range_succ, rightMassFull, Nat.choose_succ_succ, mul_comm,
    Nat.add_sub_cancel_left, add_assoc]

private theorem no_four_quarters_offset2_two_prime_powers {p q ell a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (ha : 0 < a) (hb : 0 < b)
    (hpBig : 2 ^ (ell ^ c) < p) (hq8 : 8 < q)
    (hLink : p ^ a * ell ^ c + 2 = 2 * q ^ b + 3) :
    ¬ FourQuarters (p ^ a * ell ^ c + 2) := by
  rintro ⟨A, B, C, D, hQ⟩
  obtain ⟨hlA, hlB, hlC, hlD⟩ := four_left_mass_exact hp hell hell2 ha hpBig hQ
  let Q := q ^ b
  let n := 2 * Q + 3
  let _ : Fact q.Prime := ⟨hq⟩
  have hQ' : IsFourQuarters n A B C D := by dsimp only [n, Q]; rwa [← hLink]
  have ⟨hA, hB, hC, hD, _, _, _, _, _, _, _, hWA, hWB, hWC, hWD⟩ := hQ'
  have hbig : 3 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hqTarget : (2 : ℕ) ^ (2 * Q + 1) ≡ 8 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    push_cast
    rw [show 2 * Q + 1 = Q + Q + 1 by omega, pow_add, pow_add,
      show (2 : ZMod q) ^ Q = 2 from ZMod.pow_card_pow (2 : ZMod q)]
    norm_num
  have hn₂ : n - 2 = 2 * Q + 1 := by dsimp [n]; omega
  have hqMass {S : Finset ℕ} (hS : S ⊆ row n) (hWt : weight n S = 2 ^ (n - 2)) :
      rightMassFull Q (foldedCount n S) ≡ 8 [MOD q] := by
    have h := weight_modEq_folded (m := Q + 1) hS (coeffRight Q)
      (fun _ hi => mod_right hq (rfl : q ^ b = Q) hbig hi)
    change weight n S ≡ ∑ i ∈ range (Q + 2), foldedCount n S i * coeffRight Q i [MOD q] at h
    rw [sum_mass_right_full hbig, hWt, hn₂] at h
    exact h.symm.trans hqTarget
  have hs0 := folded_count_sum_four hQ' (by dsimp [n]; omega : 0 ≤ n)
  have hs1 := folded_count_sum_four hQ' (by dsimp [n]; omega : 1 ≤ n)
  have hs2 := folded_count_sum_four hQ' (by dsimp [n]; omega : 2 ≤ n)
  have hs3 := folded_count_sum_four hQ' (by dsimp [n]; omega : 3 ≤ n)
  have hsQ := folded_count_sum_four hQ' (by dsimp [n]; omega : Q ≤ n)
  have hsQ1 := folded_count_sum_four hQ' (by dsimp [n]; omega : Q + 1 ≤ n)
  have hrsum : rightMassFull Q (foldedCount n A) + rightMassFull Q (foldedCount n B) +
      rightMassFull Q (foldedCount n C) + rightMassFull Q (foldedCount n D) = 4 * 8 := by
    unfold rightMassFull
    omega
  obtain ⟨hrA, hrB, hrC, hrD⟩ := same_target_of_four hq8
    (hqMass hA hWA) (hqMass hB hWB) (hqMass hC hWC) (hqMass hD hWD) hrsum
  have hLink' : p ^ a * ell ^ c + 2 = n := hLink
  rw [hLink'] at hlA hlB hlC hlD
  have bound {f : ℕ → ℕ} (hl : leftMassFull f = 2) (hr : rightMassFull Q f = 8) :
      2 * f (Q + 1) ≤ f 0 := by
    unfold leftMassFull at hl
    unfold rightMassFull at hr
    omega
  have := bound hlA hrA
  have := bound hlB hrB
  have := bound hlC hrC
  have := bound hlD hrD
  omega

private def ExcludedByFourQuarterProjections (n : ℕ) : Prop :=
  (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
    2 ^ (ell ^ c) < p ∧ 2 ^ (2 ^ (k + 1) - 1) < q ∧
    n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
  (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
    2 ^ (ell ^ c) < p ∧ 8 < q ∧
    n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3)

private theorem no_four_quarters_of_projections {n : ℕ}
    (h : ExcludedByFourQuarterProjections n) : ¬ FourQuarters n := by
  rcases h with ⟨p, q, ell, a, b, c, k, hp, hq, hell, hell2, ha, hb, hpBig, hqBig, rfl, hEq⟩ |
    ⟨p, q, ell, a, b, c, hp, hq, hell, hell2, ha, hb, hpBig, hq8, rfl, hEq⟩
  · exact no_four_quarters_offset2_binary hp hq hell hell2 ha hb hpBig hqBig hEq
  · exact no_four_quarters_offset2_two_prime_powers hp hq hell hell2 ha hb hpBig hq8 hEq

/-! ## Reduced hypotheses and main reduction theorem -/

/-- Four-quarter partition where both endpoints lie in the same block (`0 ∈ A` and `n ∈ A`,
with `B, C, D` interior), after 4-way endpoint-preserving Lucas compression and the
sharp 4-quarter joint digit projections. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U₁ U₂ U₃ U₄ : Finset ℕ,
        U₁ ⊆ range (b + 1) ∧ U₂ ⊆ Ioo 0 b ∧ U₃ ⊆ Ioo 0 b ∧ U₄ ⊆ Ioo 0 b ∧
        Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₁ U₄ ∧
        Disjoint U₂ U₃ ∧ Disjoint U₂ U₄ ∧ Disjoint U₃ U₄ ∧
        0 ∈ U₁ ∧ b ∈ U₁ ∧
        (∑ i ∈ U₁, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₂, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₃, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₄, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c) < p ∧ 2 ^ (2 ^ (k + 1) - 1) < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
        (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c) < p ∧ 8 < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3))) →
    (¬ ∃ k : ℕ, (2 * k + 1).Prime ∧ n = 4 * k + 1) →
    ∀ A B C D : Finset ℕ,
      A ⊆ range (n + 1) → B ⊆ Ioo 0 n → C ⊆ Ioo 0 n → D ⊆ Ioo 0 n →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      A ∪ B ∪ C ∪ D = range (n + 1) →
      0 ∈ A → n ∈ A →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ C, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ D, n.choose i) = 2 ^ (n - 2) → False

/-- Four-quarter partition where endpoints lie in distinct blocks (`0 ∈ A` and `n ∈ B`,
with `C, D` interior), after 4-way endpoint-preserving Lucas compression and the
sharp 4-quarter joint digit projections. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U₁ U₂ U₃ U₄ : Finset ℕ,
        U₁ ⊆ range (b + 1) ∧ U₂ ⊆ range (b + 1) ∧ U₃ ⊆ Ioo 0 b ∧ U₄ ⊆ Ioo 0 b ∧
        Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₁ U₄ ∧
        Disjoint U₂ U₃ ∧ Disjoint U₂ U₄ ∧ Disjoint U₃ U₄ ∧
        0 ∈ U₁ ∧ b ∈ U₂ ∧
        (∑ i ∈ U₁, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₂, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₃, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ U₄, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c) < p ∧ 2 ^ (2 ^ (k + 1) - 1) < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
        (∃ p q ell a b c : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c) < p ∧ 8 < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = 2 * q ^ b + 3))) →
    (¬ ∃ k : ℕ, (2 * k + 1).Prime ∧ n = 4 * k + 1) →
    ∀ A B C D : Finset ℕ,
      A ⊆ range (n + 1) → B ⊆ range (n + 1) → C ⊆ Ioo 0 n → D ⊆ Ioo 0 n →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      A ∪ B ∪ C ∪ D = range (n + 1) →
      0 ∈ A → n ∈ B →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ C, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ D, n.choose i) = 2 ^ (n - 2) → False

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn ho hprime hmod _ _ hshape A₀ B₀ C₀ hA₀ hB₀ hC₀ hAB₀ hAC₀ hBC₀ hWA₀ hWB₀ hWC₀
  have hQ₀ := four_quarters_of_three hn hA₀ hB₀ hC₀ hAB₀ hAC₀ hBC₀ hWA₀ hWB₀ hWC₀
  have hproj : ¬ ExcludedByFourQuarterProjections n :=
    fun h => no_four_quarters_of_projections h ⟨_, _, _, _, hQ₀⟩
  rcases four_quarters_normalize hQ₀ with ⟨A, B, C, D, hQ, h0A, hnA⟩ | ⟨A, B, C, D, hQ, h0A, hnB⟩
  · have ⟨hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, hu, hWA, hWB, hWC, hWD⟩ := hQ
    have hBi : B ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hB (disjoint_left.mp hAB h0A) (disjoint_left.mp hAB hnA)
    have hCi : C ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hC (disjoint_left.mp hAC h0A) (disjoint_left.mp hAC hnA)
    have hDi : D ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hD (disjoint_left.mp hAD h0A) (disjoint_left.mp hAD hnA)
    have hcomp : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
        p ≤ 2 ^ (b - 1) ∧ ∃ U₁ U₂ U₃ U₄ : Finset ℕ,
          U₁ ⊆ range (b + 1) ∧ U₂ ⊆ Ioo 0 b ∧ U₃ ⊆ Ioo 0 b ∧ U₄ ⊆ Ioo 0 b ∧
          Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₁ U₄ ∧
          Disjoint U₂ U₃ ∧ Disjoint U₂ U₄ ∧ Disjoint U₃ U₄ ∧
          0 ∈ U₁ ∧ b ∈ U₁ ∧
          (∑ i ∈ U₁, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₂, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₃, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₄, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := by
      intro p e b hp hp2 he hb hf
      have hpos : 0 < p ^ e := pow_pos hp.pos _
      exact ⟨(hmod p e b hp he hb hf).1,
        compressed p e b A, compressed p e b B, compressed p e b C, compressed p e b D,
        filter_subset _ _, compressed_interior hpos (hf ▸ hBi),
        compressed_interior hpos (hf ▸ hCi), compressed_interior hpos (hf ▸ hDi),
        compressed_disjoint hAB, compressed_disjoint hAC, compressed_disjoint hAD,
        compressed_disjoint hBC, compressed_disjoint hBD, compressed_disjoint hCD,
        zero_mem_compressed h0A, top_mem_compressed (hf ▸ hnA),
        compress_quarter_weight hp hp2 hb (hf ▸ hA) (hf ▸ hWA),
        compress_quarter_weight hp hp2 hb (hf ▸ hB) (hf ▸ hWB),
        compress_quarter_weight hp hp2 hb (hf ▸ hC) (hf ▸ hWC),
        compress_quarter_weight hp hp2 hb (hf ▸ hD) (hf ▸ hWD)⟩
    exact h1 n hn ho hprime hcomp hproj hshape A B C D hA hBi hCi hDi
      hAB hAC hAD hBC hBD hCD hu h0A hnA hWA hWB hWC hWD
  · have ⟨hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD, hu, hWA, hWB, hWC, hWD⟩ := hQ
    have hCi : C ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hC (disjoint_left.mp hAC h0A) (disjoint_left.mp hBC hnB)
    have hDi : D ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hD (disjoint_left.mp hAD h0A) (disjoint_left.mp hBD hnB)
    have hcomp : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
        p ≤ 2 ^ (b - 1) ∧ ∃ U₁ U₂ U₃ U₄ : Finset ℕ,
          U₁ ⊆ range (b + 1) ∧ U₂ ⊆ range (b + 1) ∧ U₃ ⊆ Ioo 0 b ∧ U₄ ⊆ Ioo 0 b ∧
          Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₁ U₄ ∧
          Disjoint U₂ U₃ ∧ Disjoint U₂ U₄ ∧ Disjoint U₃ U₄ ∧
          0 ∈ U₁ ∧ b ∈ U₂ ∧
          (∑ i ∈ U₁, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₂, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₃, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ U₄, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := by
      intro p e b hp hp2 he hb hf
      have hpos : 0 < p ^ e := pow_pos hp.pos _
      exact ⟨(hmod p e b hp he hb hf).1,
        compressed p e b A, compressed p e b B, compressed p e b C, compressed p e b D,
        filter_subset _ _, filter_subset _ _,
        compressed_interior hpos (hf ▸ hCi), compressed_interior hpos (hf ▸ hDi),
        compressed_disjoint hAB, compressed_disjoint hAC, compressed_disjoint hAD,
        compressed_disjoint hBC, compressed_disjoint hBD, compressed_disjoint hCD,
        zero_mem_compressed h0A, top_mem_compressed (hf ▸ hnB),
        compress_quarter_weight hp hp2 hb (hf ▸ hA) (hf ▸ hWA),
        compress_quarter_weight hp hp2 hb (hf ▸ hB) (hf ▸ hWB),
        compress_quarter_weight hp hp2 hb (hf ▸ hC) (hf ▸ hWC),
        compress_quarter_weight hp hp2 hb (hf ▸ hD) (hf ▸ hWD)⟩
    exact h2 n hn ho hprime hcomp hproj hshape A B C D hA hB hCi hDi
      hAB hAC hAD hBC hBD hCD hu h0A hnB hWA hWB hWC hWD

end OMA.R_oeis_a397501_R1_H2_R1_H2_R1_H1_R1
