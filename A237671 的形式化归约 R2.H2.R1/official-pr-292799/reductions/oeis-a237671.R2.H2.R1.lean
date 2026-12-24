import OMAReductions.R_oeis_a237671_R2

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Small-base elimination (`3 ≤ B ≤ 8`), digit-monotonicity, and universal-carry bounds for A237671.R2.H2

This reduction of `OMA.R_oeis_a237671_R2.H2` proves two structural ingredients:

1. **Exact small-base elimination (`3 ≤ B ≤ 8`)**: using a linear-time pair iterator
   `bPair B k = (b B k, b B (k + 1))`, we certify that the sorted-digit Fibonacci sequence
   `b B` enters a periodic cycle with all terms strictly below `B^2` (for `B ∈ {4, 6, 7, 8}`)
   or `B` (for `B ∈ {3, 5}`). Consequently `H2` holds vacuously for every `3 ≤ B ≤ 8`.
2. **Digit-monotonicity and universal-carry constraints (`9 ≤ B`)**: for any fixed point `x < B^(m+1)`
   of `sortDigits B`, its padded base-`B` digits are nonincreasing from LSB to MSB, so
   `x / B^m ≤ x % B` (minimum digit ≤ maximum digit). For any candidate pair `(x, y)` in
   `R2.H2` with `B^(m+1) + B^m ≤ x + y` and `¬ B ∣ x + y`, this forces:
   - `B ≤ x / B^m + y / B^m` (the sum of the two minimum digits is at least `B`, so every column carries),
   - `B + 1 ≤ x % B + y % B` (the units column strictly carries with nonzero remainder).

The remaining bases `9 ≤ B` are split by base parity into odd bases (`H1`) and even bases (`H2`),
each equipped with the proved digit-monotonicity and carry bounds.
-/

namespace A237671R2H2

open OMA.S_oeis_a237671

private def bPair (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := bPair B k
    (p.2, sortDigits B (p.2 + p.1))

private lemma bPair_eq (B k : ℕ) : bPair B k = (b B k, b B (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPair, ih, b]

private lemma bPair_periodic (B N p : ℕ) (h : bPair B N = bPair B (N + p)) :
    ∀ t : ℕ, bPair B (N + t) = bPair B (N + p + t) := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 : N + (t + 1) = (N + t) + 1 := by omega
    have h2 : N + p + (t + 1) = (N + p + t) + 1 := by omega
    rw [h1, h2, bPair, bPair, ih]

private lemma bPair_fst_lt_of_periodic (B N p bound : ℕ) (hp : 0 < p)
    (hper : bPair B N = bPair B (N + p))
    (hinit : ∀ j < N + p, (bPair B j).1 < bound) :
    ∀ k : ℕ, (bPair B k).1 < bound := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < N + p
    · exact hinit k hk
    · have hk' : N + p ≤ k := by omega
      have heq : bPair B (k - p) = bPair B k := by
        have hper' := bPair_periodic B N p hper (k - p - N)
        have h1 : N + (k - p - N) = k - p := by omega
        have h2 : N + p + (k - p - N) = k := by omega
        rwa [h1, h2] at hper'
      rw [← heq]
      exact ih (k - p) (by omega)

private def checkBounded (B N p bound : ℕ) : Bool :=
  (bPair B N == bPair B (N + p)) &&
  (List.range (N + p)).all (fun j => decide ((bPair B j).1 < bound))

private lemma bounded_of_check (B N p bound : ℕ) (hp : 0 < p)
    (h : checkBounded B N p bound = true) : ∀ k : ℕ, b B k < bound := by
  simp only [checkBounded, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  intro k
  have hk := bPair_fst_lt_of_periodic B N p bound hp h.1 h.2 k
  rwa [bPair_eq] at hk

private lemma b_lt_of_bounded {B m₀ : ℕ} (hB : 3 ≤ B)
    (hb : ∀ k : ℕ, b B k < B ^ m₀) :
    ∀ m ≥ m₀, ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
      (∀ j ≤ k + 1, b B j < B ^ (m + 1)) →
      let x := b B k
      let y := b B (k + 1)
      2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
      ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
      (∃ d < B, x = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
      (∃ e < B, y = Nat.ofDigits B (List.replicate (m + 1) e)) := by
  intro m hm k _ _ x y hx _ _ _ _ _
  have h1 : b B k < B ^ m₀ := hb k
  have h2 : B ^ m₀ ≤ B ^ m := Nat.pow_le_pow_right (by omega) hm
  have h3 : B ^ m ≤ 2 * B ^ m := by omega
  change 2 * B ^ m ≤ b B k at hx
  omega

private lemma check_B3 : checkBounded 3 1 3 3 = true := by decide
private lemma check_B4 : checkBounded 4 1 16 16 = true := by decide
private lemma check_B5 : checkBounded 5 1 6 5 = true := by decide
set_option maxRecDepth 100000 in
private lemma check_B6 : checkBounded 6 1 20 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
private lemma check_B7 : checkBounded 7 1 24 49 = true := by decide +kernel
set_option maxRecDepth 100000 in
private lemma check_B8 : checkBounded 8 1 16 64 = true := by decide +kernel

private lemma sort_pad (xs : List ℕ) (k : ℕ) :
    (xs ++ List.replicate k 0).insertionSort (fun x y : ℕ => y ≤ x) =
      xs.insertionSort (fun x y : ℕ => y ≤ x) ++ List.replicate k 0 := by
  apply List.Perm.eq_of_pairwise' (r := (fun x y : ℕ => y ≤ x))
  · exact List.pairwise_insertionSort _ _
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_insertionSort _ _, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (by simp)
    · intro a _ c hc
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
      exact Nat.zero_le _
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort (fun x y : ℕ => y ≤ x) xs).append_right _).symm

private lemma padded_sort (B M x : ℕ) :
    Nat.ofDigits B ((Nat.digitsAppend B M x).insertionSort (fun x y : ℕ => y ≤ x)) =
      sortDigits B x := by
  simp [Nat.digitsAppend, sort_pad, sortDigits]

private lemma sort_fixed (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    sortDigits B (sortDigits B x) = sortDigits B x := by
  let ds := (Nat.digits B x).insertionSort (fun x y : ℕ => y ≤ x)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd)
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  change sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ds
  rw [← padded_sort B ds.length, he,
      (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _).insertionSort_eq]

private lemma term_fixed (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    sortDigits B (b B k) = b B k := by
  cases k with
  | zero => simp [b, sortDigits]
  | succ k =>
    cases k with
    | zero => simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB, List.insertionSort]
    | succ k => exact sort_fixed B hB _

private lemma msb_le_lsb_of_sorted {B m x : ℕ} (hB : 2 ≤ B)
    (hx : x < B ^ (m + 1)) (hfix : sortDigits B x = x) :
    x / B ^ m ≤ x % B := by
  let ds := (Nat.digitsAppend B (m + 1) x).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = m + 1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hval : Nat.ofDigits B ds = x := (padded_sort B (m + 1) x).trans hfix
  have hd : ∀ d ∈ ds, d < B := fun d hh =>
    Nat.lt_of_mem_digitsAppend hB (m + 1) d ((List.mem_insertionSort _).mp hh)
  have hp : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  -- Express ds via head and via init ++ [last]
  cases hds : ds with
  | nil => exact (hne hds).elim
  | cons d0 tl =>
    have hd0 : d0 < B := hd d0 (by simp [hds])
    have hmod : x % B = d0 := by
      rw [← hval, hds, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    have hrev : ∃ pre dlast, ds = pre ++ [dlast] := by
      refine ⟨ds.dropLast, ds.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨pre, dlast, hsplit⟩ := hrev
    have hpre_len : pre.length = m := by
      have : (pre ++ [dlast]).length = m + 1 := by rwa [← hsplit]
      simp at this
      exact this
    have hpre_lt : Nat.ofDigits B pre < B ^ m := by
      have hpre_d : ∀ d ∈ pre, d < B := fun d h => hd d (by rw [hsplit]; simp [h])
      have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
      rwa [hpre_len] at hb
    have hdiv : x / B ^ m = dlast := by
      have hx' : x = Nat.ofDigits B pre + B ^ m * dlast := by
        rw [← hval, hsplit, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
      rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) m),
          Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
    rw [hdiv, hmod]
    have hmem : dlast ∈ d0 :: tl := by
      rw [← hds, hsplit]
      simp
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_rfl
    · rw [hds] at hp
      exact (List.pairwise_cons.mp hp).1 dlast htl

private lemma carry_bounds {B m x y : ℕ} (hB : 2 ≤ B)
    (hx_lt : x < B ^ (m + 1)) (hy_lt : y < B ^ (m + 1))
    (hx_fix : sortDigits B x = x) (hy_fix : sortDigits B y = y)
    (hndiv : ¬ B ∣ x + y) (hsum : B ^ (m + 1) + B ^ m ≤ x + y) :
    x / B ^ m ≤ x % B ∧ y / B ^ m ≤ y % B ∧
      B ≤ x / B ^ m + y / B ^ m ∧ B + 1 ≤ x % B + y % B := by
  have hx_mono := msb_le_lsb_of_sorted hB hx_lt hx_fix
  have hy_mono := msb_le_lsb_of_sorted hB hy_lt hy_fix
  have hBm_pos : 0 < B ^ m := pow_pos (by omega) m
  have hx_eq : x = B ^ m * (x / B ^ m) + x % B ^ m := (Nat.div_add_mod x (B ^ m)).symm
  have hy_eq : y = B ^ m * (y / B ^ m) + y % B ^ m := (Nat.div_add_mod y (B ^ m)).symm
  have hx_rem : x % B ^ m < B ^ m := Nat.mod_lt x hBm_pos
  have hy_rem : y % B ^ m < B ^ m := Nat.mod_lt y hBm_pos
  have hmsb_sum : B ≤ x / B ^ m + y / B ^ m := by
    by_contra hlt
    push Not at hlt
    have hle : x / B ^ m + y / B ^ m + 1 ≤ B := by omega
    have hmul : B ^ m * (x / B ^ m + y / B ^ m + 1) ≤ B ^ m * B :=
      Nat.mul_le_mul_left (B ^ m) hle
    have hpow : B ^ m * B = B ^ (m + 1) := (pow_succ B m).symm
    have hbound : x + y < B ^ (m + 1) + B ^ m := by
      have : x + y = B ^ m * (x / B ^ m + y / B ^ m) + x % B ^ m + y % B ^ m := by
        rw [Nat.mul_add]; omega
      rw [Nat.mul_add, Nat.mul_one, hpow] at hmul
      omega
    omega
  have hlsb_sum : B + 1 ≤ x % B + y % B := by
    have hge : B ≤ x % B + y % B := by omega
    have hne : x % B + y % B ≠ B := by
      intro heq
      apply hndiv
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_self]
    omega
  exact ⟨hx_mono, hy_mono, hmsb_sum, hlsb_sum⟩

end A237671R2H2

namespace OMA.R_oeis_a237671_R2_H2_R1
open OMA.S_oeis_a237671 A237671R2H2

/-- Odd bases `B ≥ 9`: in sufficiently wide windows, every overflowing pair with
leading digits ≥ 2, non-divisible sum, digit monotonicity, and universal column carries
consists of two constant words. -/
def H1 : Prop := ∀ B : ℕ, 9 ≤ B → B % 2 = 1 → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k + 1, OMA.S_oeis_a237671.b B j < B ^ (m + 1)) →
    let x := OMA.S_oeis_a237671.b B k
    let y := OMA.S_oeis_a237671.b B (k + 1)
    2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
      ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
      x / B ^ m ≤ x % B → y / B ^ m ≤ y % B →
      B ≤ x / B ^ m + y / B ^ m → B + 1 ≤ x % B + y % B →
        (∃ d < B, x = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
        (∃ e < B, y = Nat.ofDigits B (List.replicate (m + 1) e))

/-- Even bases `B ≥ 9`: in sufficiently wide windows, every overflowing pair with
leading digits ≥ 2, non-divisible sum, digit monotonicity, and universal column carries
consists of two constant words. -/
def H2 : Prop := ∀ B : ℕ, 9 ≤ B → B % 2 = 0 → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k + 1, OMA.S_oeis_a237671.b B j < B ^ (m + 1)) →
    let x := OMA.S_oeis_a237671.b B k
    let y := OMA.S_oeis_a237671.b B (k + 1)
    2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
      ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
      x / B ^ m ≤ x % B → y / B ^ m ≤ y % B →
      B ≤ x / B ^ m + y / B ^ m → B + 1 ≤ x % B + y % B →
        (∃ d < B, x = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
        (∃ e < B, y = Nat.ofDigits B (List.replicate (m + 1) e))

theorem main : H1 → H2 → OMA.R_oeis_a237671_R2.H2 := by
  intro hodd heven B hB
  by_cases hsmall : B ≤ 8
  · interval_cases B
    · exact ⟨1, b_lt_of_bounded (by omega) (bounded_of_check 3 1 3 3 (by decide) check_B3)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_check 4 1 16 16 (by decide) check_B4)⟩
    · exact ⟨1, b_lt_of_bounded (by omega) (bounded_of_check 5 1 6 5 (by decide) check_B5)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_check 6 1 20 36 (by decide) check_B6)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_check 7 1 24 49 (by decide) check_B7)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_check 8 1 16 64 (by decide) check_B8)⟩
  · have h9 : 9 ≤ B := by omega
    have h2 : 2 ≤ B := by omega
    rcases (show B % 2 = 1 ∨ B % 2 = 0 by omega) with hpar | hpar
    · obtain ⟨m₀, hm₀⟩ := hodd B h9 hpar
      refine ⟨m₀, fun m hm k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum => ?_⟩
      obtain ⟨hxm, hym, hmsb, hlsb⟩ := carry_bounds h2 hx_hi hy_hi
        (term_fixed B h2 k) (term_fixed B h2 (k + 1)) hndiv hsum
      exact hm₀ m hm k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum hxm hym hmsb hlsb
    · obtain ⟨m₀, hm₀⟩ := heven B h9 hpar
      refine ⟨m₀, fun m hm k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum => ?_⟩
      obtain ⟨hxm, hym, hmsb, hlsb⟩ := carry_bounds h2 hx_hi hy_hi
        (term_fixed B h2 k) (term_fixed B h2 (k + 1)) hndiv hsum
      exact hm₀ m hm k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum hxm hym hmsb hlsb

end OMA.R_oeis_a237671_R2_H2_R1
