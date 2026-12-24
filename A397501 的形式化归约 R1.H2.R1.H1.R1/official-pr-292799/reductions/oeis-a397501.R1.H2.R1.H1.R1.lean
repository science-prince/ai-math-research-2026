import OMAReductions.R_oeis_a397501_R1_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
Boundary quarter pairs (`0 ∈ A ∪ B ∨ n ∈ A ∪ B`) on remaining odd rows.
By swapping blocks and reflecting indices (`j ↦ n - j`), every boundary
quarter pair normalizes to `0 ∈ A`, splitting into three endpoint regimes:
same-block endpoints (`0 ∈ A ∧ n ∈ A`), split endpoints (`0 ∈ A ∧ n ∈ B`),
and single endpoint (`0 ∈ A ∧ n ∉ A ∪ B`). Endpoint-preserving Lucas
compression carries each regime to every prime-power cofactor, and three
coupled joint digit projections eliminate infinite families of rows from
both unit-endpoint regimes (`0 ∈ A ∧ n ∉ A`).
-/

open Finset Nat

namespace OMA.R_oeis_a397501_R1_H2_R1_H1_R1

/-! ## Basic definitions and symmetry normalization -/

private abbrev row (n : ℕ) := range (n + 1)

private def weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

private def IsQuarterPair (n : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ row n ∧ B ⊆ row n ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

private def UnitEndpointPair (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, IsQuarterPair n A B ∧ 0 ∈ A ∧ n ∉ A

private def reflect (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun j => n - j)

private theorem reflect_subset {n : ℕ} {S : Finset ℕ} (hS : S ⊆ row n) :
    reflect n S ⊆ row n := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  have hj' := mem_range.mp (hS hj)
  exact mem_range.mpr (by omega)

private theorem reflect_disjoint {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ row n) (hB : B ⊆ row n) (hd : Disjoint A B) :
    Disjoint (reflect n A) (reflect n B) := by
  rw [disjoint_left]
  intro i hiA hiB
  obtain ⟨j, hjA, hji⟩ := mem_image.mp hiA
  obtain ⟨k, hkB, hki⟩ := mem_image.mp hiB
  have hj' := mem_range.mp (hA hjA)
  have hk' := mem_range.mp (hB hkB)
  have hjk : j = k := by omega
  exact disjoint_left.mp hd hjA (hjk ▸ hkB)

private theorem weight_reflect {n : ℕ} {S : Finset ℕ} (hS : S ⊆ row n) :
    weight n (reflect n S) = weight n S := by
  unfold weight reflect
  rw [sum_image]
  · apply sum_congr rfl
    intro j hj
    exact Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp (hS hj)))
  · intro j hj k hk hjk
    have hj' := mem_range.mp (hS hj)
    have hk' := mem_range.mp (hS hk)
    dsimp at hjk
    omega

private theorem zero_mem_reflect {n : ℕ} {S : Finset ℕ} (hn : n ∈ S) :
    0 ∈ reflect n S :=
  mem_image.mpr ⟨n, hn, Nat.sub_self n⟩

private theorem quarter_pair_swap {n : ℕ} {A B : Finset ℕ} (h : IsQuarterPair n A B) :
    IsQuarterPair n B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

private theorem quarter_pair_reflect {n : ℕ} {A B : Finset ℕ} (h : IsQuarterPair n A B) :
    IsQuarterPair n (reflect n A) (reflect n B) :=
  ⟨reflect_subset h.1, reflect_subset h.2.1, reflect_disjoint h.1 h.2.1 h.2.2.1,
    (weight_reflect h.1).trans h.2.2.2.1, (weight_reflect h.2.1).trans h.2.2.2.2⟩

private theorem normalize_boundary_pair {n : ℕ} {A B : Finset ℕ}
    (h : IsQuarterPair n A B) (hb : 0 ∈ A ∪ B ∨ n ∈ A ∪ B) :
    ∃ A' B' : Finset ℕ, IsQuarterPair n A' B' ∧ 0 ∈ A' := by
  rcases hb with h0 | hn
  · rcases mem_union.mp h0 with h0A | h0B
    · exact ⟨A, B, h, h0A⟩
    · exact ⟨B, A, quarter_pair_swap h, h0B⟩
  · rcases mem_union.mp hn with hnA | hnB
    · exact ⟨reflect n A, reflect n B, quarter_pair_reflect h, zero_mem_reflect hnA⟩
    · exact ⟨reflect n B, reflect n A, quarter_pair_reflect (quarter_pair_swap h),
        zero_mem_reflect hnB⟩

/-! ## Endpoint-preserving Lucas compression -/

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

private theorem top_notMem_compressed {p e b : ℕ} {S : Finset ℕ} (htop : p ^ e * b ∉ S) :
    b ∉ compressed p e b S :=
  fun h => htop (mem_filter.mp h).2

private theorem subset_Ioo_of_notMem_ends {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ row n) (h0 : 0 ∉ S) (hn : n ∉ S) : S ⊆ Ioo 0 n := by
  intro i hi
  have hi' := mem_range.mp (hS hi)
  have hne0 : i ≠ 0 := fun h => h0 (h ▸ hi)
  have hnen : i ≠ n := fun h => hn (h ▸ hi)
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private theorem compress_weights {p b e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    {A B : Finset ℕ} (h : IsQuarterPair (p ^ e * b) A B) :
    weight b (compressed p e b A) ≡ 2 ^ (b - 2) [MOD p] ∧
      weight b (compressed p e b B) ≡ 2 ^ (b - 2) [MOD p] := by
  have hpow := quarter_power_modEq hp hp2 e (b - 2)
  rw [Nat.sub_add_cancel hb] at hpow
  exact ⟨(weight_compressed hp e b h.1).symm.trans (h.2.2.2.1.symm ▸ hpow),
    (weight_compressed hp e b h.2.1).symm.trans (h.2.2.2.2.symm ▸ hpow)⟩

/-! ## Folded counts and Lucas digit projections -/

private def foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ S then 1 else 0) + (if n - i ∈ S then 1 else 0)

private theorem folded_count_add_le_two {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
    foldedCount n A i + foldedCount n B i ≤ 2 := by
  have at_most_one (j : ℕ) : (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) ≤ 1 := by
    by_cases hA : j ∈ A
    · simp [hA, fun hB => disjoint_left.mp hd hA hB]
    · by_cases hB : j ∈ B <;> simp [hA, hB]
  have h := Nat.add_le_add (at_most_one i) (at_most_one (n - i))
  simpa only [foldedCount, add_add_add_comm] using h

private theorem folded_count_zero_of_unit {n : ℕ} {A : Finset ℕ} (h0 : 0 ∈ A) (hn : n ∉ A) :
    foldedCount n A 0 = 1 := by
  simp [foldedCount, h0, hn]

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

private theorem weight_modEq_folded {m p : ℕ} {A : Finset ℕ} (hA : A ⊆ range (2 * m + 2))
    (w : ℕ → ℕ) (h : ∀ i < m + 1, (2 * m + 1).choose i ≡ w i [MOD p]) :
    weight (2 * m + 1) A ≡ ∑ i ∈ range (m + 1), foldedCount (2 * m + 1) A i * w i [MOD p] := by
  rw [weight_eq_folded hA]
  exact Nat.ModEq.sum (fun i hi => (h i (mem_range.mp hi)).mul_left _)

private theorem sum_choose_truncate {N k : ℕ} (h : k + 1 ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ range N, f i * k.choose i = ∑ i ∈ range (k + 1), f i * k.choose i := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hn
  have hi : k < i := by simpa [mem_range] using hn
  rw [Nat.choose_eq_zero_of_lt hi, mul_zero]

private theorem same_target_of_small_total {p x y t : ℕ} (ht : t < p)
    (hx : x ≡ t [MOD p]) (hy : y ≡ t [MOD p]) (hs : x + y < 2 * t + p) :
    x = t ∧ y = t := by
  have hrx : x % p = t := (show x % p = t % p from hx).trans (Nat.mod_eq_of_lt ht)
  have hry : y % p = t := (show y % p = t % p from hy).trans (Nat.mod_eq_of_lt ht)
  have hx' := Nat.mod_add_div x p
  have hy' := Nat.mod_add_div y p
  rw [hrx] at hx'
  rw [hry] at hy'
  have hd : x / p + y / p = 0 := by
    by_contra hn
    have hp := Nat.mul_le_mul_left p (show 1 ≤ x / p + y / p from Nat.pos_of_ne_zero hn)
    simp only [mul_one, mul_add] at hp
    omega
  have hx0 : x / p = 0 := Nat.eq_zero_of_add_eq_zero_right hd
  have hy0 : y / p = 0 := Nat.eq_zero_of_add_eq_zero_left hd
  exact ⟨by simpa [hx0] using hx'.symm, by simpa [hy0] using hy'.symm⟩

/-! ## Joint digit projection 1: two prime powers `p^a = 2*q^b + 1` -/

private def coeffRight (Q i : ℕ) : ℕ :=
  if i < Q then (3 : ℕ).choose i else 2 * (3 : ℕ).choose (i - Q)

private theorem mod_left {p a Q i : ℕ} (hp : p.Prime) (hP : p ^ a = 2 * Q + 1)
    (hQ : 0 < Q) (hi : i < Q + 2) :
    (2 * Q + 3).choose i ≡ (2 : ℕ).choose i [MOD p] := by
  have h := choose_modEq_affine hp a 1 2 i (by omega : 2 < p ^ a)
  rw [mul_one, hP, Nat.mod_eq_of_lt (by omega : i < 2 * Q + 1),
    Nat.div_eq_of_lt (by omega : i < 2 * Q + 1), Nat.choose_zero_right, mul_one] at h
  exact h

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

private def leftMassFull (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + f 2

private def rightMassFull (Q : ℕ) (f : ℕ → ℕ) : ℕ :=
  f 0 + 3 * f 1 + 3 * f 2 + f 3 + 2 * f Q + 6 * f (Q + 1)

private theorem sum_mass_left_full {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℕ) :
    ∑ i ∈ range (Q + 2), f i * (2 : ℕ).choose i = leftMassFull f := by
  rw [sum_choose_truncate (by omega : 2 + 1 ≤ Q + 2)]
  norm_num [sum_range_succ, leftMassFull, Nat.choose_succ_succ, mul_comm]

private theorem sum_mass_right_full {Q : ℕ} (hQ : 3 < Q) (f : ℕ → ℕ) :
    ∑ i ∈ range (Q + 2), f i * coeffRight Q i = rightMassFull Q f := by
  rw [sum_range_add]
  have hlo : ∑ i ∈ range Q, f i * coeffRight Q i = ∑ i ∈ range 4, f i * (3 : ℕ).choose i :=
    (sum_congr rfl (fun i hi => by simp [coeffRight, mem_range.mp hi])).trans
      (sum_choose_truncate (by omega : 3 + 1 ≤ Q) _)
  rw [hlo]
  norm_num [coeffRight, sum_range_succ, rightMassFull, Nat.choose_succ_succ, mul_comm,
    Nat.add_sub_cancel_left, add_assoc]

private theorem first_two_counts_full {m p a : ℕ} (hp : p.Prime) (hp4 : 4 < p) (hm : 2 ≤ m)
    (hP : p ^ a = 2 * m - 1) {A B : Finset ℕ}
    (hPair : IsQuarterPair (2 * m + 1) A B) :
    leftMassFull (foldedCount (2 * m + 1) A) = 2 ∧
      leftMassFull (foldedCount (2 * m + 1) B) = 2 := by
  have ⟨hA, hB, hAB, hWA, hWB⟩ := hPair
  obtain ⟨Q, rfl⟩ : ∃ Q, m = Q + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpPow : p ^ a = 2 * Q + 1 := by omega
  have ht : (2 : ℕ) ^ (2 * (Q + 1) + 1 - 2) ≡ 2 [MOD p] := by
    rw [show 2 * (Q + 1) + 1 - 2 = 2 * Q + 1 by omega, ← hpPow]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
      push_cast
      exact ZMod.pow_card_pow (2 : ZMod p))
  have hmass {S : Finset ℕ} (hS : S ⊆ row (2 * (Q + 1) + 1))
      (hWt : weight (2 * (Q + 1) + 1) S = 2 ^ (2 * (Q + 1) + 1 - 2)) :
      leftMassFull (foldedCount (2 * (Q + 1) + 1) S) ≡ 2 [MOD p] := by
    have h := weight_modEq_folded (m := Q + 1) hS ((2 : ℕ).choose)
      (fun _ hi => mod_left hp hpPow (by omega) hi)
    rw [sum_mass_left_full (by omega), hWt] at h
    exact h.symm.trans ht
  have hc0 := folded_count_add_le_two (n := 2 * (Q + 1) + 1) hAB 0
  have hc1 := folded_count_add_le_two (n := 2 * (Q + 1) + 1) hAB 1
  have hc2 := folded_count_add_le_two (n := 2 * (Q + 1) + 1) hAB 2
  exact same_target_of_small_total (by omega) (hmass hA hWA) (hmass hB hWB)
    (by unfold leftMassFull; omega)

private theorem incompatible_unit_counts {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℕ}
    (ha0 : a₀ = 1)
    (h0 : a₀ + b₀ ≤ 2) (h2 : a₂ + b₂ ≤ 2) (h3 : a₃ + b₃ ≤ 2) (h4 : a₄ + b₄ ≤ 2)
    (hP : a₀ + 2 * a₁ + a₂ = 2) (hP' : b₀ + 2 * b₁ + b₂ = 2)
    (hQ : a₀ + 3 * a₁ + 3 * a₂ + a₃ + 2 * a₄ + 6 * a₅ = 8)
    (hQ' : b₀ + 3 * b₁ + 3 * b₂ + b₃ + 2 * b₄ + 6 * b₅ = 8) : False := by
  have ha1 : a₁ = 0 := by omega
  have ha2 : a₂ = 1 := by omega
  have ha5 : a₅ = 0 := by omega
  have hb5 : b₅ = 0 := by omega
  omega

private theorem no_unit_pair_two_prime_powers {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp4 : 4 < p) (hq16 : 16 < q)
    (hb : 0 < b) (hP : p ^ a = 2 * q ^ b + 1) :
    ¬ UnitEndpointPair (2 * q ^ b + 3) := by
  let Q := q ^ b
  let n := 2 * Q + 3
  let t := (2 : ℕ) ^ (2 * Q + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hbig : 3 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hqTarget : t ≡ 8 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    dsimp only [t]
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
  rintro ⟨A, B, hPair, h0A, hnA⟩
  have ⟨hA, hB, hDis, hWA, hWB⟩ := hPair
  let f := foldedCount n A
  let g := foldedCount n B
  have hcounts (i : ℕ) : f i + g i ≤ 2 := folded_count_add_le_two hDis i
  have hqBound : rightMassFull Q f + rightMassFull Q g < 2 * 8 + q := by
    have h0 := hcounts 0
    have h1 := hcounts 1
    have h2 := hcounts 2
    have h3 := hcounts 3
    have h4 := hcounts Q
    have h5 := hcounts (Q + 1)
    unfold rightMassFull
    omega
  obtain ⟨hP1, hP2⟩ := first_two_counts_full (m := Q + 1) hp hp4 (by omega)
    (show p ^ a = 2 * (Q + 1) - 1 by omega) hPair
  obtain ⟨hQ1, hQ2⟩ := same_target_of_small_total (show 8 < q by omega)
    (hqMass hA hWA) (hqMass hB hWB) hqBound
  have hf0 : f 0 = 1 := folded_count_zero_of_unit h0A hnA
  exact incompatible_unit_counts hf0 (hcounts 0) (hcounts 2) (hcounts 3) (hcounts Q)
    hP1 hP2 hQ1 hQ2

/-! ## Joint digit projection 2: binary upper digit `n = q^b * 2^(k+1) + 1` -/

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

private theorem first_pair_even_binary_upper_digit {q b k : ℕ}
    (hq : q.Prime) (hb : 0 < b) (hqBig : 2 ^ (2 ^ (k + 1)) < q)
    {A B : Finset ℕ} (hPair : IsQuarterPair (q ^ b * 2 ^ (k + 1) + 1) A B) :
    2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) A 0 +
        foldedCount (q ^ b * 2 ^ (k + 1) + 1) A 1) ∧
      2 ∣ (foldedCount (q ^ b * 2 ^ (k + 1) + 1) B 0 +
        foldedCount (q ^ b * 2 ^ (k + 1) + 1) B 1) := by
  have ⟨hA, hB, hAB, hWA, hWB⟩ := hPair
  let Q := q ^ b
  let K : ℕ := 2 ^ (k + 1)
  let n := Q * K + 1
  let t : ℕ := 2 ^ (K - 1)
  let _ : Fact q.Prime := ⟨hq⟩
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have ht : 2 ≤ t := Nat.le_pow (show 0 < K - 1 by omega)
  have hHalf : (2 : ℕ) ^ K = 2 * t := by
    change (2 : ℕ) ^ K = 2 * 2 ^ (K - 1)
    nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ K by omega)]
    rw [pow_succ']
  have hq2 : 2 < q := by
    change (2 : ℕ) ^ K < q at hqBig
    rw [hHalf] at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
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
    have h := Nat.ModEq.sum (s := S) (fun i _ =>
      choose_modEq_affine hq b K 1 i hQ)
    change weight n S ≡ ∑ i ∈ S, digitWeight Q K i [MOD q] at h
    rw [hWt] at h
    exact h.symm.trans htMod
  have hmass : (∑ i ∈ A, digitWeight Q K i) + ∑ i ∈ B, digitWeight Q K i ≤
      ∑ i ∈ row n, digitWeight Q K i := by
    rw [← sum_union hAB]
    exact sum_le_sum_of_subset (union_subset hA hB)
  have htotal : ∑ i ∈ row n, digitWeight Q K i = 2 * t * 2 := by
    have h := sum_digit_projection (K := K) (r := 1) hQ
    rw [pow_succ, hHalf] at h
    exact h
  have hs : (∑ i ∈ A, digitWeight Q K i) + ∑ i ∈ B, digitWeight Q K i < 2 * t + q := by
    change (2 : ℕ) ^ K < q at hqBig
    rw [hHalf] at hqBig
    omega
  obtain ⟨ha, hb'⟩ := same_target_of_small_total (show t < q by
    change (2 : ℕ) ^ K < q at hqBig
    rw [hHalf] at hqBig
    omega) (hproj hWA) (hproj hWB) hs
  have even_t : t ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have hmA := sum_digit_weight_parity_full (k := k) hQ hA
  have hmB := sum_digit_weight_parity_full (k := k) hQ hB
  change (∑ i ∈ A, digitWeight Q K i) ≡ foldedCount n A 0 + foldedCount n A 1 [MOD 2] at hmA
  change (∑ i ∈ B, digitWeight Q K i) ≡ foldedCount n B 0 + foldedCount n B 1 [MOD 2] at hmB
  rw [ha] at hmA
  rw [hb'] at hmB
  exact ⟨Nat.modEq_zero_iff_dvd.mp (hmA.symm.trans even_t),
    Nat.modEq_zero_iff_dvd.mp (hmB.symm.trans even_t)⟩

private theorem no_unit_pair_binary_upper_digit {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp4 : 4 < p) (hb : 0 < b)
    (hqBig : 2 ^ (2 ^ (k + 1)) < q) (hpPow : p ^ a = q ^ b * 2 ^ (k + 1) - 1) :
    ¬ UnitEndpointPair (q ^ b * 2 ^ (k + 1) + 1) := by
  let Q := q ^ b
  let K : ℕ := 2 ^ (k + 1)
  let n := Q * K + 1
  let m := Q * 2 ^ k
  have hq2 : 2 < q := by
    have h2K : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
    have h4 : 2 ^ 2 ≤ (2 : ℕ) ^ K := Nat.pow_le_pow_right (by decide) h2K
    change (2 : ℕ) ^ K < q at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hm : 2 ≤ m := by
    have h := Nat.mul_le_mul (show 2 ≤ Q by omega) (Nat.one_le_pow k 2 (by decide))
    simpa only [mul_one] using h
  have hQK : Q * K = 2 * m := by simp [Q, K, m, pow_succ, mul_left_comm, mul_comm]
  have hn : n = 2 * m + 1 := congrArg (· + 1) hQK
  have hpEq : p ^ a = 2 * m - 1 := by simpa only [hQK] using (show p ^ a = Q * K - 1 from hpPow)
  change ¬ UnitEndpointPair n
  rintro ⟨A, B, hPair, h0A, hnA⟩
  obtain ⟨⟨u, hu⟩, _⟩ := first_pair_even_binary_upper_digit hq hb hqBig hPair
  have hleft := first_two_counts_full hp hp4 hm hpEq (by simpa only [hn] using hPair)
  rw [← hn] at hleft
  have hf0 : foldedCount n A 0 = 1 := folded_count_zero_of_unit h0A hnA
  unfold leftMassFull at hleft
  change foldedCount n A 0 + foldedCount n A 1 = 2 * u at hu
  omega

/-! ## Joint digit projection 3: mixed upper digits `p^a * ell^c + 2 = q^b * 2^(k+1) + 1` -/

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

private theorem incompatible_unit_even_counts {ell a₀ a₁ a₂ b₀ b₁ b₂ : ℕ}
    (hell2 : 2 < ell)
    (ha0 : a₀ = 1) (h₀ : a₀ + b₀ ≤ 2) (h₁ : a₁ + b₁ ≤ 2) (h₂ : a₂ + b₂ ≤ 2)
    (ha : 2 ∣ a₀ + a₁) (hb : 2 ∣ b₀ + b₁)
    (ham : a₀ + 2 * a₁ + a₂ ≡ 2 [MOD ell])
    (hbm : b₀ + 2 * b₁ + b₂ ≡ 2 [MOD ell]) : False := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have ha1 : a₁ = 1 := by omega
  have hb0_cases : b₀ = 0 ∨ b₀ = 1 := by omega
  rcases hb0_cases with hb0 | hb0
  · have hb1 : b₁ = 0 := by omega
    have hbm' : b₂ ≡ 2 [MOD ell] := by simpa only [hb0, hb1, mul_zero, zero_add] using hbm
    have hb2 : b₂ = 2 := hbm'.eq_of_lt_of_lt (by omega) hell2
    have ha2 : a₂ = 0 := by omega
    have ham' : 3 ≡ 2 [MOD ell] := by simpa only [ha0, ha1, ha2] using ham
    have h32 : ell ∣ 3 - 2 := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 3)).mp ham'.symm
    have hle : ell ≤ 1 := Nat.le_of_dvd (by decide) h32
    omega
  · have hb1 : b₁ = 1 := by omega
    have ham' : 3 + a₂ ≡ 2 [MOD ell] := by simpa only [ha0, ha1] using ham
    have hbm' : 3 + b₂ ≡ 2 [MOD ell] := by simpa only [hb0, hb1] using hbm
    have hdA : ell ∣ a₂ + 1 := by
      have h := (Nat.modEq_iff_dvd' (by omega : 2 ≤ 3 + a₂)).mp ham'.symm
      rwa [show 3 + a₂ - 2 = a₂ + 1 by omega] at h
    have hdB : ell ∣ b₂ + 1 := by
      have h := (Nat.modEq_iff_dvd' (by omega : 2 ≤ 3 + b₂)).mp hbm'.symm
      rwa [show 3 + b₂ - 2 = b₂ + 1 by omega] at h
    have hleA : ell ≤ a₂ + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdA
    have hleB : ell ≤ b₂ + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdB
    omega

private theorem no_unit_pair_mixed_digits {p q ell a b c k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (ha : 0 < a) (hb : 0 < b)
    (hpBig : 2 ^ (ell ^ c + 1) < p) (hqBig : 2 ^ (2 ^ (k + 1)) < q)
    (hLink : p ^ a * ell ^ c + 2 = q ^ b * 2 ^ (k + 1) + 1) :
    ¬ UnitEndpointPair (p ^ a * ell ^ c + 2) := by
  let P := p ^ a
  let C := ell ^ c
  let n := P * C + 2
  let t : ℕ := 2 ^ C
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact ell.Prime := ⟨hell⟩
  have hC : 0 < C := pow_pos hell.pos _
  have ht : 2 ≤ t := Nat.le_pow hC
  have hthreshold : t * 2 < p := by
    simpa only [pow_succ] using hpBig
  have hP : 2 < P := lt_of_lt_of_le (by omega) (Nat.le_pow ha)
  have hEq : n = q ^ b * 2 ^ (k + 1) + 1 := hLink
  have hpTarget : (2 : ℕ) ^ (n - 2) ≡ t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n - 2 = P * C by dsimp only [n]; omega]
    dsimp only [t]
    push_cast
    rw [pow_mul, show (2 : ZMod p) ^ P = 2 from ZMod.pow_card_pow _]
  have hproj {S : Finset ℕ} (hWt : weight n S = 2 ^ (n - 2)) :
      (∑ i ∈ S, digitProjection P C 2 i) ≡ t [MOD p] := by
    have h := Nat.ModEq.sum (s := S) (fun i _ => choose_modEq_affine hp a C 2 i hP)
    change weight n S ≡ ∑ i ∈ S, digitProjection P C 2 i [MOD p] at h
    rw [hWt] at h
    exact h.symm.trans hpTarget
  change ¬ UnitEndpointPair n
  rintro ⟨A, B, hPair, h0A, hnA⟩
  have ⟨hA, hB, hdis, hWA, hWB⟩ := hPair
  obtain ⟨hEvenA, hEvenB⟩ := first_pair_even_binary_upper_digit hq hb hqBig
    (by rwa [← hEq] : IsQuarterPair (q ^ b * 2 ^ (k + 1) + 1) A B)
  rw [← hEq] at hEvenA hEvenB
  have hmass : (∑ i ∈ A, digitProjection P C 2 i) + ∑ i ∈ B, digitProjection P C 2 i ≤
      ∑ i ∈ row n, digitProjection P C 2 i := by
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset (union_subset hA hB)
  have htotal : ∑ i ∈ row n, digitProjection P C 2 i = 4 * t := by
    have h := sum_digit_projection (K := C) (r := 2) hP
    have hPow : (2 : ℕ) ^ (C + 2) = 4 * t := by
      dsimp only [t]; rw [pow_add]; norm_num; rw [mul_comm]
    rw [hPow] at h
    exact h
  obtain ⟨ha', hb'⟩ := same_target_of_small_total (show t < p by omega) (hproj hWA) (hproj hWB)
    (by omega)
  have hModEll : t ≡ 2 [MOD ell] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ ell).mp
    dsimp only [t]
    push_cast
    exact ZMod.pow_card_pow (2 : ZMod ell)
  have ham := sum_projection_mod_upper_prime_full (c := c) hP hell hA
  have hbm := sum_projection_mod_upper_prime_full (c := c) hP hell hB
  rw [ha'] at ham
  rw [hb'] at hbm
  have hcap (i : ℕ) := folded_count_add_le_two (n := n) hdis i
  have hf0 : foldedCount n A 0 = 1 := folded_count_zero_of_unit h0A hnA
  exact incompatible_unit_even_counts hell2 hf0 (hcap 0) (hcap 1) (hcap 2) hEvenA hEvenB
    (ham.symm.trans hModEll) (hbm.symm.trans hModEll)

private def ExcludedByUnitJointProjections (n : ℕ) : Prop :=
  (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 16 < q ∧ 0 < b ∧
    p ^ a = 2 * q ^ b + 1 ∧ n = 2 * q ^ b + 3) ∨
  (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 0 < b ∧ 2 ^ (2 ^ (k + 1)) < q ∧
    p ^ a = q ^ b * 2 ^ (k + 1) - 1 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
  (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
    2 ^ (ell ^ c + 1) < p ∧ 2 ^ (2 ^ (k + 1)) < q ∧
    n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1)

private theorem no_unit_pair_of_joint_projections {n : ℕ}
    (h : ExcludedByUnitJointProjections n) : ¬ UnitEndpointPair n := by
  rcases h with ⟨p, q, a, b, hp, hq, hp4, hq16, hb, hf, rfl⟩ |
    ⟨p, q, a, b, k, hp, hq, hp4, hb, hqBig, hf, rfl⟩ |
    ⟨p, q, ell, a, b, c, k, hp, hq, hell, hell2, ha, hb, hpBig, hqBig, rfl, hEq⟩
  · exact no_unit_pair_two_prime_powers hp hq hp4 hq16 hb hf
  · exact no_unit_pair_binary_upper_digit hp hq hp4 hb hqBig hf
  · exact no_unit_pair_mixed_digits hp hq hell hell2 ha hb hpBig hqBig hEq

/-! ## Reduced hypotheses and main reduction theorem -/

/-- Same-endpoint boundary quarter pair (`0 ∈ A` and `n ∈ A`, with `B` interior),
after endpoint-preserving Lucas compression on every odd prime-power divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ,
        U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        0 ∈ U ∧ b ∈ U ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    ∀ A B : Finset ℕ, A ⊆ range (n + 1) → B ⊆ Ioo 0 n → Disjoint A B →
      0 ∈ A → n ∈ A →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) → False

/-- Split-endpoint boundary quarter pair (`0 ∈ A` and `n ∈ B`), after
endpoint-preserving Lucas compression and the three unit-endpoint joint projections. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ,
        U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
        0 ∈ U ∧ b ∈ V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 16 < q ∧ 0 < b ∧
          p ^ a = 2 * q ^ b + 1 ∧ n = 2 * q ^ b + 3) ∨
        (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 0 < b ∧ 2 ^ (2 ^ (k + 1)) < q ∧
          p ^ a = q ^ b * 2 ^ (k + 1) - 1 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
        (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c + 1) < p ∧ 2 ^ (2 ^ (k + 1)) < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1))) →
    ∀ A B : Finset ℕ, A ⊆ range (n + 1) → B ⊆ range (n + 1) → Disjoint A B →
      0 ∈ A → n ∈ B →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) → False

/-- Single-endpoint boundary quarter pair (`0 ∈ A`, `n ∉ A`, with `B` interior), after
endpoint-preserving Lucas compression and the three unit-endpoint joint projections. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ,
        U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
      ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        0 ∈ U ∧ b ∉ U ∧
        (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p]) →
    (¬ ((∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 16 < q ∧ 0 < b ∧
          p ^ a = 2 * q ^ b + 1 ∧ n = 2 * q ^ b + 3) ∨
        (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 4 < p ∧ 0 < b ∧ 2 ^ (2 ^ (k + 1)) < q ∧
          p ^ a = q ^ b * 2 ^ (k + 1) - 1 ∧ n = q ^ b * 2 ^ (k + 1) + 1) ∨
        (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
          2 ^ (ell ^ c + 1) < p ∧ 2 ^ (2 ^ (k + 1)) < q ∧
          n = p ^ a * ell ^ c + 2 ∧ n = q ^ b * 2 ^ (k + 1) + 1))) →
    ∀ A B : Finset ℕ, A ⊆ range (n + 1) → B ⊆ Ioo 0 n → Disjoint A B →
      0 ∈ A → n ∉ A →
      (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) →
      (∑ i ∈ B, n.choose i) = 2 ^ (n - 2) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397501_R1_H2_R1.H1 := by
  intro h1 h2 h3
  change ∀ n : ℕ,
    (2 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p ^ e * b →
        p ≤ 2 ^ (b - 1) ∧ ∃ U V : Finset ℕ,
          U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
          (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p])) →
    ∀ A B : Finset ℕ,
      (A ⊆ range (n + 1) ∧ B ⊆ range (n + 1) ∧ Disjoint A B ∧
        (∑ i ∈ A, n.choose i) = 2 ^ (n - 2) ∧ (∑ i ∈ B, n.choose i) = 2 ^ (n - 2)) →
      (0 ∈ A ∪ B ∨ n ∈ A ∪ B) → False
  intro n ⟨hn, ho, hprime, hmod⟩ A₀ B₀ hPair₀ hbd
  obtain ⟨A, B, hPair, h0A⟩ := normalize_boundary_pair hPair₀ hbd
  have ⟨hA, hB, hDis, hWA, hWB⟩ := hPair
  have h0B : 0 ∉ B := disjoint_left.mp hDis h0A
  by_cases hnA : n ∈ A
  · have hnB : n ∉ B := disjoint_left.mp hDis hnA
    have hBi : B ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hB h0B hnB
    have hcomp : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
        ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
          0 ∈ U ∧ b ∈ U ∧
          (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
          (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := by
      intro p e b hp hp2 _ hb hf
      obtain ⟨hU, hV⟩ := compress_weights hp hp2 hb (hf ▸ hPair)
      exact ⟨compressed p e b A, compressed p e b B, filter_subset _ _,
        compressed_interior (pow_pos hp.pos _) (hf ▸ hBi),
        compressed_disjoint hDis, zero_mem_compressed h0A,
        top_mem_compressed (hf ▸ hnA), hU, hV⟩
    exact h1 n hn ho hprime hmod hcomp A B hA hBi hDis h0A hnA hWA hWB
  · have hunit : UnitEndpointPair n := ⟨A, B, hPair, h0A, hnA⟩
    have hjoint : ¬ ExcludedByUnitJointProjections n :=
      fun h => no_unit_pair_of_joint_projections h hunit
    by_cases hnB : n ∈ B
    · have hcomp : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
          ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
            0 ∈ U ∧ b ∈ V ∧
            (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
            (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := by
        intro p e b hp hp2 _ hb hf
        obtain ⟨hU, hV⟩ := compress_weights hp hp2 hb (hf ▸ hPair)
        exact ⟨compressed p e b A, compressed p e b B, filter_subset _ _, filter_subset _ _,
          compressed_disjoint hDis, zero_mem_compressed h0A,
          top_mem_compressed (hf ▸ hnB), hU, hV⟩
      exact h2 n hn ho hprime hmod hcomp hjoint A B hA hB hDis h0A hnB hWA hWB
    · have hBi : B ⊆ Ioo 0 n := subset_Ioo_of_notMem_ends hB h0B hnB
      have hcomp : ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
          ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
            0 ∈ U ∧ b ∉ U ∧
            (∑ i ∈ U, b.choose i) ≡ 2 ^ (b - 2) [MOD p] ∧
            (∑ i ∈ V, b.choose i) ≡ 2 ^ (b - 2) [MOD p] := by
        intro p e b hp hp2 _ hb hf
        obtain ⟨hU, hV⟩ := compress_weights hp hp2 hb (hf ▸ hPair)
        exact ⟨compressed p e b A, compressed p e b B, filter_subset _ _,
          compressed_interior (pow_pos hp.pos _) (hf ▸ hBi),
          compressed_disjoint hDis, zero_mem_compressed h0A,
          top_notMem_compressed (hf ▸ hnA), hU, hV⟩
      exact h3 n hn ho hprime hmod hcomp hjoint A B hA hBi hDis h0A hnA hWA hWB

end OMA.R_oeis_a397501_R1_H2_R1_H1_R1
