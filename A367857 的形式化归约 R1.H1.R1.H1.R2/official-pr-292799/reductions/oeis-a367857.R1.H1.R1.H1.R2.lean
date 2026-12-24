import OMAReductions.R_oeis_a367857_R1_H1_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# 8-bit 2-adic mirroring, rational bit-length bounds, and mod-3/mod-9 divisibility for even exponents

We strengthen the even-exponent branch `oeis-a367857.R1.H1.R1.H1` (`3^n` is never a binary
palindrome for even `n ≥ 33`) in four ways:
1. Since `3^64 ≡ 1 [MOD 256]`, the 8 low binary digits of `3^n` depend only on `n % 64`.
   For any binary palindrome `3^n` of bit-length `L ≥ 8`, the top 8 bits `topEight n` must equal
   the 8-bit reversal `mask8 (n % 64)` of `3^(n % 64) % 256`.
2. From `2^84 < 3^53` and `3^41 < 2^65`, the bit-length `L = (Nat.digits 2 (3^n)).length`
   satisfies the sharp rational sandwich `84 * n < 53 * L` and `41 * (L - 1) < 65 * n`.
3. Since `9 ∣ 3^n` for `n ≥ 2`, pairing mirrored binary digits yields exact mod-9 half-sum
   divisibility constraints for both even and odd bit-lengths, plus an active mod-3 alternating
   half-sum constraint when `L` is odd.
4. Checking the 8-bit mirror law via `Nat.log2` eliminates every even `n` in `[34, 246]` directly
   in the Lean kernel, raising the lower bound from `33` to `248`.

The remaining problem is split by the parity of the binary bit-length `bitLen n` (`H1`: even
bit-length, `H2`: odd bit-length).
-/

namespace OMA.R_oeis_a367857_R1_H1_R1_H1_R2

private def bitLen (n : ℕ) : ℕ := (Nat.digits 2 (3 ^ n)).length

private def topEight (n : ℕ) : ℕ := 3 ^ n / 2 ^ (bitLen n - 8)

private def rev8 (x : ℕ) : ℕ :=
  ((x / 1) % 2) * 128 +
  ((x / 2) % 2) * 64 +
  ((x / 4) % 2) * 32 +
  ((x / 8) % 2) * 16 +
  ((x / 16) % 2) * 8 +
  ((x / 32) % 2) * 4 +
  ((x / 64) % 2) * 2 +
  ((x / 128) % 2)

private def mask8 (r : ℕ) : ℕ := rev8 (3 ^ r % 256)

private def EvenPalMod9 (n : ℕ) : Prop :=
  9 ∣ ∑ i ∈ Finset.range (bitLen n / 2),
    (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i))

private def OddPalMod9 (n : ℕ) : Prop :=
  9 ∣ (3 ^ n / 2 ^ (bitLen n / 2) % 2) * 2 ^ (bitLen n / 2) +
    ∑ i ∈ Finset.range (bitLen n / 2),
      (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i))

private def OddPalMod3 (n : ℕ) : Prop :=
  (3 : ℤ) ∣ (-1 : ℤ) ^ (bitLen n / 2) * ((3 ^ n / 2 ^ (bitLen n / 2) % 2 : ℕ) : ℤ) +
    2 * ∑ i ∈ Finset.range (bitLen n / 2),
      (-1 : ℤ) ^ i * ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ)

private theorem periodic256 (n : ℕ) : 3 ^ n ≡ 3 ^ (n % 64) [MOD 256] := by
  have period : 3 ^ 64 ≡ 1 [MOD 256] := by decide
  calc
    3 ^ n = (3 ^ 64) ^ (n / 64) * 3 ^ (n % 64) := by
      rw [← pow_mul, ← pow_add, show 64 * (n / 64) + n % 64 = n by omega]
    _ ≡ 3 ^ (n % 64) [MOD 256] := by
      simpa only [one_pow, one_mul] using
        (period.pow (n / 64)).mul (Nat.ModEq.refl (3 ^ (n % 64)))

private theorem low_bit_mod64 {n j : ℕ} (hj : j ≤ 7) :
    3 ^ n / 2 ^ j % 2 = 3 ^ (n % 64) % 256 / 2 ^ j % 2 := by
  have hdiv : (2 : ℕ) ^ (j + 1) ∣ 256 :=
    pow_dvd_pow (2 : ℕ) (show j + 1 ≤ 8 by omega)
  have h1 : 3 ^ n % 2 ^ (j + 1) = 3 ^ (n % 64) % 2 ^ (j + 1) :=
    (periodic256 n).of_dvd hdiv
  have h2 : 3 ^ (n % 64) % 256 % 2 ^ (j + 1) = 3 ^ (n % 64) % 2 ^ (j + 1) :=
    Nat.mod_mod_of_dvd _ hdiv
  have h3 : 3 ^ n % 2 ^ (j + 1) = 3 ^ (n % 64) % 256 % 2 ^ (j + 1) := h1.trans h2.symm
  have eq := congrArg (fun a : ℕ => a / 2 ^ j) h3
  simpa only [pow_succ, Nat.mod_mul_right_div_self] using eq

private theorem mirrored_digit {xs : List ℕ} (pal : xs.Palindrome) {i j : ℕ}
    (hij : i + j + 1 = xs.length) : xs.getD i 0 = xs.getD j 0 := by
  have h := List.getElem?_reverse' (l := xs) hij
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using congrArg (fun a : Option ℕ => a.getD 0) h

private theorem mirrored_bit {n i j : ℕ} (pal : (Nat.digits 2 (3 ^ n)).Palindrome)
    (hij : i + j + 1 = bitLen n) :
    3 ^ n / 2 ^ i % 2 = 3 ^ n / 2 ^ j % 2 := by
  have h := mirrored_digit pal hij
  simpa only [Nat.getD_digits _ _ (by decide : 2 ≤ 2)] using h

private theorem bitLen_ge_eight {n : ℕ} (hn : 5 ≤ n) : 8 ≤ bitLen n := by
  have upper : 3 ^ n < 2 ^ bitLen n :=
    Nat.lt_base_pow_length_digits (b := 2) (m := 3 ^ n) (by decide)
  have lower : (3 : ℕ) ^ 5 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  by_contra! short
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show bitLen n ≤ 7 by omega)
  omega

private theorem topEight_lt_256 {n : ℕ} (hn : 5 ≤ n) : topEight n < 256 := by
  have hlen := bitLen_ge_eight hn
  unfold topEight
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  change 3 ^ n < 2 ^ 8 * 2 ^ (bitLen n - 8)
  rw [← pow_add, show 8 + (bitLen n - 8) = bitLen n by omega]
  exact Nat.lt_base_pow_length_digits (b := 2) (m := 3 ^ n) (by decide)

private theorem eq_of_bits_lt_256 {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (hbits : ∀ i : Fin 8, a / 2 ^ i.val % 2 = b / 2 ^ i.val % 2) : a = b := by
  have hsum : ∀ x : ℕ, x < 256 →
      x = ((x / 1) % 2) * 1 + ((x / 2) % 2) * 2 + ((x / 4) % 2) * 4 +
          ((x / 8) % 2) * 8 + ((x / 16) % 2) * 16 + ((x / 32) % 2) * 32 +
          ((x / 64) % 2) * 64 + ((x / 128) % 2) * 128 := by
    intro x hx; omega
  have h0 := hbits ⟨0, by decide⟩
  have h1 := hbits ⟨1, by decide⟩
  have h2 := hbits ⟨2, by decide⟩
  have h3 := hbits ⟨3, by decide⟩
  have h4 := hbits ⟨4, by decide⟩
  have h5 := hbits ⟨5, by decide⟩
  have h6 := hbits ⟨6, by decide⟩
  have h7 := hbits ⟨7, by decide⟩
  simp only [pow_zero, pow_one] at h0 h1
  norm_num at h2 h3 h4 h5 h6 h7
  rw [hsum a ha, hsum b hb, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem rev8_lt_256 (x : ℕ) : rev8 x < 256 := by
  unfold rev8
  omega

private theorem rev8_bit {x : ℕ} (hx : x < 256) (i : Fin 8) :
    rev8 x / 2 ^ i.val % 2 = x / 2 ^ (7 - i.val) % 2 := by
  have h : ∀ y : Fin 256, ∀ j : Fin 8,
      rev8 y.val / 2 ^ j.val % 2 = y.val / 2 ^ (7 - j.val) % 2 := by
    decide +kernel
  exact h ⟨x, hx⟩ i

theorem topEight_of_palindrome {n : ℕ} (hn : 5 ≤ n)
    (pal : (Nat.digits 2 (3 ^ n)).Palindrome) :
    topEight n = mask8 (n % 64) := by
  have hlen := bitLen_ge_eight hn
  have hlt1 := topEight_lt_256 hn
  have hlt2 : mask8 (n % 64) < 256 := rev8_lt_256 _
  apply eq_of_bits_lt_256 hlt1 hlt2
  intro i
  have hmir := mirrored_bit pal (i := 7 - i.val) (j := bitLen n - 8 + i.val) (by omega)
  unfold topEight mask8
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← hmir, rev8_bit (Nat.mod_lt _ (by decide))]
  exact low_bit_mod64 (by omega)

theorem bitLen_eq_log2_succ (n : ℕ) : bitLen n = Nat.log2 (3 ^ n) + 1 := by
  unfold bitLen
  have hpos : 3 ^ n ≠ 0 := by positivity
  rw [Nat.length_digits 2 (3 ^ n) (by decide) hpos, Nat.log2_eq_log_two]

theorem bitLen_lower {n : ℕ} (hn : 1 ≤ n) : 84 * n < 53 * bitLen n := by
  have h1 : (2 : ℕ) ^ 84 < 3 ^ 53 := by decide
  have h2 : 3 ^ n < 2 ^ bitLen n :=
    Nat.lt_base_pow_length_digits (b := 2) (m := 3 ^ n) (by decide)
  have h3 : (2 : ℕ) ^ (84 * n) < (2 : ℕ) ^ (53 * bitLen n) := by
    calc
      (2 : ℕ) ^ (84 * n) = (2 ^ 84) ^ n := by rw [pow_mul]
      _ < (3 ^ 53) ^ n := Nat.pow_lt_pow_left h1 (by omega)
      _ = (3 ^ n) ^ 53 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ bitLen n) ^ 53 := Nat.pow_lt_pow_left h2 (by decide)
      _ = 2 ^ (53 * bitLen n) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3

theorem bitLen_upper {n : ℕ} (hn : 1 ≤ n) : 41 * (bitLen n - 1) < 65 * n := by
  have h1 : (3 : ℕ) ^ 41 < 2 ^ 65 := by decide
  have hpos : 3 ^ n ≠ 0 := by positivity
  have hlog : 2 ^ (bitLen n - 1) ≤ 3 ^ n := by
    rw [bitLen_eq_log2_succ]
    simpa only [Nat.add_sub_cancel] using Nat.log2_self_le hpos
  have h3 : (2 : ℕ) ^ (41 * (bitLen n - 1)) < (2 : ℕ) ^ (65 * n) := by
    calc
      (2 : ℕ) ^ (41 * (bitLen n - 1)) = (2 ^ (bitLen n - 1)) ^ 41 := by
        rw [← pow_mul, mul_comm]
      _ ≤ (3 ^ n) ^ 41 := Nat.pow_le_pow_left hlog 41
      _ = (3 ^ 41) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 65) ^ n := Nat.pow_lt_pow_left h1 (by omega)
      _ = 2 ^ (65 * n) := by rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3

private theorem sum_bits_eq_mod (x k : ℕ) :
    ∑ i ∈ Finset.range k, (x / 2 ^ i % 2) * 2 ^ i = x % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    set p := 2 ^ k
    have hp : 0 < p := by positivity
    have hdiv := Nat.div_add_mod x p
    have hdiv2 := Nat.div_add_mod (x / p) 2
    have h1 : x = (p * 2) * (x / p / 2) + (x % p + x / p % 2 * p) := by
      calc
        x = p * (x / p) + x % p := hdiv.symm
        _ = p * (2 * (x / p / 2) + x / p % 2) + x % p := by rw [hdiv2]
        _ = (p * 2) * (x / p / 2) + (x % p + x / p % 2 * p) := by ring
    have h2 : x % p + x / p % 2 * p < p * 2 := by
      have hm1 : x % p < p := Nat.mod_lt x hp
      have hm2 : x / p % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (x / p) (by decide))
      calc
        x % p + x / p % 2 * p < p + x / p % 2 * p := Nat.add_lt_add_right hm1 _
        _ ≤ p + 1 * p := Nat.add_le_add_left (Nat.mul_le_mul_right p hm2) p
        _ = p * 2 := by ring
    conv_rhs => rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2]

private theorem pow_three_eq_sum_bits (n : ℕ) :
    3 ^ n = ∑ i ∈ Finset.range (bitLen n), (3 ^ n / 2 ^ i % 2) * 2 ^ i := by
  rw [sum_bits_eq_mod, Nat.mod_eq_of_lt]
  exact Nat.lt_base_pow_length_digits (b := 2) (m := 3 ^ n) (by decide)

private theorem nine_dvd_pow_three {n : ℕ} (hn : 2 ≤ n) : 9 ∣ 3 ^ n := by
  have h : 3 ^ 2 ∣ 3 ^ n := pow_dvd_pow 3 hn
  simpa using h

private theorem pow_three_eq_odd_pal_sum {n m : ℕ} (hm : bitLen n = 2 * m + 1)
    (pal : (Nat.digits 2 (3 ^ n)).Palindrome) :
    3 ^ n = (3 ^ n / 2 ^ m % 2) * 2 ^ m +
      ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i)) := by
  have href : ∑ x ∈ Finset.range m, (3 ^ n / 2 ^ (m + 1 + x) % 2) * 2 ^ (m + 1 + x) =
      ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ (bitLen n - 1 - i) := by
    rw [← Finset.sum_range_reflect
      (fun x => (3 ^ n / 2 ^ (m + 1 + x) % 2) * 2 ^ (m + 1 + x)) m]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hidx : m + 1 + (m - 1 - i) = bitLen n - 1 - i := by omega
    rw [hidx, mirrored_bit pal (i := bitLen n - 1 - i) (j := i) (by omega)]
  have hcomb : (∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ i) +
      (∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ (bitLen n - 1 - i)) =
      ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    3 ^ n = ∑ i ∈ Finset.range (bitLen n), (3 ^ n / 2 ^ i % 2) * 2 ^ i :=
      pow_three_eq_sum_bits n
    _ = ∑ i ∈ Finset.range ((m + 1) + m), (3 ^ n / 2 ^ i % 2) * 2 ^ i := by
      rw [hm, show 2 * m + 1 = (m + 1) + m by omega]
    _ = (∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ i) +
        (3 ^ n / 2 ^ m % 2) * 2 ^ m +
        ∑ x ∈ Finset.range m, (3 ^ n / 2 ^ (m + 1 + x) % 2) * 2 ^ (m + 1 + x) := by
      rw [Finset.sum_range_add, Finset.sum_range_succ]
    _ = (3 ^ n / 2 ^ m % 2) * 2 ^ m +
        ((∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ i) +
         ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ (bitLen n - 1 - i)) := by
      rw [href]; ring
    _ = (3 ^ n / 2 ^ m % 2) * 2 ^ m +
        ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i)) := by
      rw [hcomb]

theorem evenPalMod9_of_palindrome {n : ℕ} (hn : 2 ≤ n)
    (heven : Even (bitLen n)) (pal : (Nat.digits 2 (3 ^ n)).Palindrome) :
    EvenPalMod9 n := by
  rcases heven with ⟨m, hm⟩
  have hm_eq : bitLen n / 2 = m := by omega
  have href : ∑ x ∈ Finset.range m, (3 ^ n / 2 ^ (m + x) % 2) * 2 ^ (m + x) =
      ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ (bitLen n - 1 - i) := by
    rw [← Finset.sum_range_reflect (fun x => (3 ^ n / 2 ^ (m + x) % 2) * 2 ^ (m + x)) m]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hidx : m + (m - 1 - i) = bitLen n - 1 - i := by omega
    rw [hidx, mirrored_bit pal (i := bitLen n - 1 - i) (j := i) (by omega)]
  have hsum : 3 ^ n = ∑ i ∈ Finset.range m,
      (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i)) := by
    calc
      3 ^ n = ∑ i ∈ Finset.range (bitLen n), (3 ^ n / 2 ^ i % 2) * 2 ^ i :=
        pow_three_eq_sum_bits n
      _ = ∑ i ∈ Finset.range (m + m), (3 ^ n / 2 ^ i % 2) * 2 ^ i := by rw [hm]
      _ = (∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ i) +
          ∑ x ∈ Finset.range m, (3 ^ n / 2 ^ (m + x) % 2) * 2 ^ (m + x) := Finset.sum_range_add _ m m
      _ = (∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ i) +
          ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * 2 ^ (bitLen n - 1 - i) := by rw [href]
      _ = ∑ i ∈ Finset.range m, (3 ^ n / 2 ^ i % 2) * (2 ^ i + 2 ^ (bitLen n - 1 - i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  unfold EvenPalMod9
  rw [hm_eq, ← hsum]
  exact nine_dvd_pow_three hn

theorem oddPalMod9_of_palindrome {n : ℕ} (hn : 2 ≤ n)
    (hodd : Odd (bitLen n)) (pal : (Nat.digits 2 (3 ^ n)).Palindrome) :
    OddPalMod9 n := by
  rcases hodd with ⟨m, hm⟩
  have hm_eq : bitLen n / 2 = m := by omega
  have hsum := pow_three_eq_odd_pal_sum hm pal
  unfold OddPalMod9
  rw [hm_eq, ← hsum]
  exact nine_dvd_pow_three hn

theorem oddPalMod3_of_palindrome {n : ℕ} (hn : 1 ≤ n)
    (hodd : Odd (bitLen n)) (pal : (Nat.digits 2 (3 ^ n)).Palindrome) :
    OddPalMod3 n := by
  rcases hodd with ⟨m, hm⟩
  have hm_eq : bitLen n / 2 = m := by omega
  have h2mod : (2 : ℤ) ≡ (-1 : ℤ) [ZMOD 3] := by decide
  have hpow : ∀ k : ℕ, (2 : ℤ) ^ k ≡ (-1 : ℤ) ^ k [ZMOD 3] := fun k => h2mod.pow k
  have h3dvd : (3 : ℤ) ∣ ((3 ^ n : ℕ) : ℤ) := by
    have : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    exact_mod_cast this
  have hsum := pow_three_eq_odd_pal_sum hm pal
  have hmod_mid : ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ) * (2 : ℤ) ^ m ≡
      (-1 : ℤ) ^ m * ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ) [ZMOD 3] := by
    have h := (Int.ModEq.refl ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ)).mul (hpow m)
    rwa [mul_comm ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ) ((-1 : ℤ) ^ m)] at h
  have hmod_pair : ∀ i ∈ Finset.range m,
      ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ) * ((2 : ℤ) ^ i + (2 : ℤ) ^ (bitLen n - 1 - i)) ≡
      2 * ((-1 : ℤ) ^ i * ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ)) [ZMOD 3] := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpar : (-1 : ℤ) ^ (bitLen n - 1 - i) = (-1 : ℤ) ^ i := by
      have hdiff : bitLen n - 1 - i = 2 * (m - i) + i := by omega
      rw [hdiff, pow_add, pow_mul]
      norm_num
    have hadd : (2 : ℤ) ^ i + (2 : ℤ) ^ (bitLen n - 1 - i) ≡ 2 * (-1 : ℤ) ^ i [ZMOD 3] := by
      have h := (hpow i).add (hpow (bitLen n - 1 - i))
      rw [hpar, ← two_mul] at h
      exact h
    have hmul := (Int.ModEq.refl ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ)).mul hadd
    convert hmul using 1
    ring
  have hmod_sum : ∑ i ∈ Finset.range m,
        ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ) * ((2 : ℤ) ^ i + (2 : ℤ) ^ (bitLen n - 1 - i)) ≡
      2 * ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ) [ZMOD 3] := by
    rw [Finset.mul_sum]
    exact Int.ModEq.sum hmod_pair
  have hmod_all : ((3 ^ n : ℕ) : ℤ) ≡
      (-1 : ℤ) ^ m * ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ) +
        2 * ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ) [ZMOD 3] := by
    have hcast : ((3 ^ n : ℕ) : ℤ) =
        ((3 ^ n / 2 ^ m % 2 : ℕ) : ℤ) * (2 : ℤ) ^ m +
        ∑ i ∈ Finset.range m,
          ((3 ^ n / 2 ^ i % 2 : ℕ) : ℤ) * ((2 : ℤ) ^ i + (2 : ℤ) ^ (bitLen n - 1 - i)) := by
      exact_mod_cast hsum
    rw [hcast]
    exact hmod_mid.add hmod_sum
  unfold OddPalMod3
  rw [hm_eq]
  exact (Int.modEq_zero_iff_dvd.mp (hmod_all.symm.trans (Int.modEq_zero_iff_dvd.mpr h3dvd)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite_even {n : ℕ} (lo : 33 ≤ n) (hi : n ≤ 247) (heven : Even n) :
    topEight n ≠ mask8 (n % 64) := by
  have htable : ∀ k : Fin 107,
      let m := 34 + 2 * k.val
      3 ^ m / 2 ^ (Nat.log2 (3 ^ m) + 1 - 8) ≠ mask8 (m % 64) := by
    decide +kernel
  have hidx : (n - 34) / 2 < 107 := by omega
  have hne := htable ⟨(n - 34) / 2, hidx⟩
  have hrec : 34 + 2 * ((n - 34) / 2) = n := by
    rcases heven with ⟨k, rfl⟩
    omega
  simpa only [topEight, bitLen_eq_log2_succ, hrec] using hne

def H1 : Prop :=
  ∀ n : ℕ, 248 ≤ n → Even n → Even (bitLen n) →
    topEight n = mask8 (n % 64) →
    84 * n < 53 * bitLen n → 41 * (bitLen n - 1) < 65 * n →
    EvenPalMod9 n →
    ¬ (Nat.digits 2 (3 ^ n)).Palindrome

def H2 : Prop :=
  ∀ n : ℕ, 248 ≤ n → Even n → Odd (bitLen n) →
    topEight n = mask8 (n % 64) →
    84 * n < 53 * bitLen n → 41 * (bitLen n - 1) < 65 * n →
    OddPalMod3 n → OddPalMod9 n →
    ¬ (Nat.digits 2 (3 ^ n)).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a367857_R1_H1_R1.H1 := by
  intro hevenLen hoddLen n hn heven _ pal
  change (Nat.digits 2 (3 ^ n)).Palindrome at pal
  have htop8 := topEight_of_palindrome (by omega) pal
  by_cases hsmall : n ≤ 247
  · exact finite_even hn hsmall heven htop8
  have hlo := bitLen_lower (by omega : 1 ≤ n)
  have hhi := bitLen_upper (by omega : 1 ≤ n)
  rcases Nat.even_or_odd (bitLen n) with hlen | hlen
  · exact hevenLen n (by omega) heven hlen htop8 hlo hhi
      (evenPalMod9_of_palindrome (by omega) hlen pal) pal
  · exact hoddLen n (by omega) heven hlen htop8 hlo hhi
      (oddPalMod3_of_palindrome (by omega) hlen pal)
      (oddPalMod9_of_palindrome (by omega) hlen pal) pal

end OMA.R_oeis_a367857_R1_H1_R1_H1_R2
