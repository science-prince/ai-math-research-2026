import OMAReductions.R_oeis_a367857_R1_H2_R1
import Mathlib

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Third-digit mirroring, quadratic base-plus-one alternating-sum divisibility, and logarithmic bounds for odd-length overflow palindromes

We strengthen the odd-length overflow branch `R1.H2.R1.H2` for `(b + 1)^n` in base `b` (`3 ≤ b < n`) in four ways:
1. Computing `(b + 1)^n mod b^3` yields the exact third low digit `(n / b + C(n, 2)) % b`, which by palindrome
   symmetry must match the third most-significant digit, extending the 2-digit `OuterCheck` to `OuterThreeCheck`.
2. Since `n ≥ 13 ≥ 2`, `(b + 1)^2 ∣ (b + 1)^n`. For an odd-length palindrome of length `L = 2m + 1`, expanding
   `b^k + b^(2m - k)` and `b^m` modulo `(b + 1)^2` yields a common unit factor `1 - m (b + 1)`, forcing
   `(b + 1)^2` itself to divide the alternating digit sum `2 * ∑_{k < m} (-1)^k d_k + (-1)^m d_m`.
3. Overflow `n + 1 < L` implies `((L - 1 - n) : ℝ) * b * log b < n`. When `n` is even and `L` is odd,
   parity forces `L ≥ n + 3`, doubling the logarithmic lower bound to `2 * b * log b < n`.
4. All remaining cases with `13 ≤ n ≤ 24` are eliminated directly.

The surviving problem is split by the parity of `n` (`H1`: even `n`, `H2`: odd `n`).
-/

namespace OMA.R_oeis_a367857_R1_H2_R1_H2_R1

private def digitLen (n b : ℕ) : ℕ := (Nat.digits b ((b + 1) ^ n)).length

private def OuterThreeCheck (n b : ℕ) : Prop :=
  (b + 1) ^ n / b ^ (digitLen n b - 1) % b = 1 ∧
  (b + 1) ^ n / b ^ (digitLen n b - 2) % b = n % b ∧
  (b + 1) ^ n / b ^ (digitLen n b - 3) % b = (n / b + n.choose 2) % b

private def OddPalModSqCheck (n b : ℕ) : Prop :=
  ((b + 1 : ℤ) ^ 2 ∣
    2 * (∑ k ∈ Finset.range (digitLen n b / 2),
      (-1 : ℤ) ^ k * ((Nat.digits b ((b + 1) ^ n)).getD k 0 : ℤ)) +
    (-1 : ℤ) ^ (digitLen n b / 2) *
      ((Nat.digits b ((b + 1) ^ n)).getD (digitLen n b / 2) 0 : ℤ))

private theorem lowPowerCube (n b : ℕ) :
    (b + 1) ^ n ≡ 1 + n * b + n.choose 2 * b ^ 2 [MOD b ^ 3] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have cube : (b : ZMod (b ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ((b : ZMod (b ^ 3)) + 1) n, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination (n.choose 2 : ZMod (b ^ 3)) * cube

private theorem thirdLowDigit {n b : ℕ} (hb : 2 ≤ b) :
    (b + 1) ^ n / b ^ 2 % b = (n / b + n.choose 2) % b := by
  have hmod : (b + 1) ^ n % (b ^ 2 * b) = (1 + n * b + n.choose 2 * b ^ 2) % (b ^ 2 * b) := by
    have h : (b + 1) ^ n % b ^ 3 = (1 + n * b + n.choose 2 * b ^ 2) % b ^ 3 := lowPowerCube n b
    rwa [show b ^ 3 = b ^ 2 * b by ring] at h
  have hdiv := congrArg (fun x : ℕ => x / b ^ 2) hmod
  simp only [Nat.mod_mul_right_div_self] at hdiv
  have hb2 : 0 < b ^ 2 := by positivity
  rw [Nat.add_mul_div_right _ _ hb2] at hdiv
  have hnb : (1 + n * b) / b ^ 2 = n / b := by
    have hsplit : 1 + n * b = (1 + n % b * b) + (n / b) * b ^ 2 := by
      have hdm := Nat.div_add_mod n b
      nlinarith
    rw [hsplit, Nat.add_mul_div_right _ _ hb2]
    have hlt : 1 + n % b * b < b ^ 2 := by
      have hrem : n % b + 1 ≤ b := Nat.mod_lt n (by omega)
      nlinarith
    rw [Nat.div_eq_of_lt hlt, zero_add]
  rw [hnb] at hdiv
  exact hdiv

private theorem mirror_getD {D : List ℕ} (pal : D.Palindrome) {i j : ℕ}
    (hij : i + j + 1 = D.length) : D.getD i 0 = D.getD j 0 := by
  have h := List.getElem?_reverse' (l := D) hij
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using congrArg (fun a : Option ℕ => a.getD 0) h

theorem checked_third_digit {n b : ℕ} (hb : 2 ≤ b) (hlen : 3 ≤ digitLen n b)
    (pal : (Nat.digits b ((b + 1) ^ n)).Palindrome) :
    (b + 1) ^ n / b ^ (digitLen n b - 3) % b = (n / b + n.choose 2) % b := by
  have hm := mirror_getD pal (i := 2) (j := digitLen n b - 3) (by unfold digitLen at hlen ⊢; omega)
  simp only [Nat.getD_digits _ _ hb] at hm
  exact hm.symm.trans (thirdLowDigit hb)

private theorem sub_one_pow_mod_sq (x : ℤ) (j : ℕ) :
    (x - 1) ^ j ≡ (-1 : ℤ) ^ j * (1 - (j : ℤ) * x) [ZMOD x ^ 2] := by
  induction j with
  | zero => simp [Int.ModEq.refl]
  | succ j ih =>
    rw [pow_succ (x - 1) j]
    have hmul := ih.mul_right (x - 1)
    have hdiff :
        (-1 : ℤ) ^ j * (1 - (j : ℤ) * x) * (x - 1) -
          (-1 : ℤ) ^ (j + 1) * (1 - ((j + 1 : ℕ) : ℤ) * x) =
        (-1 : ℤ) ^ j * (-(j : ℤ)) * x ^ 2 := by
      rw [pow_succ (-1 : ℤ) j]
      push_cast
      ring
    have hstep :
        (-1 : ℤ) ^ j * (1 - (j : ℤ) * x) * (x - 1) ≡
          (-1 : ℤ) ^ (j + 1) * (1 - ((j + 1 : ℕ) : ℤ) * x) [ZMOD x ^ 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((-1 : ℤ) ^ j * (-(j : ℤ))), ?_⟩
      linarith
    exact hmul.trans hstep

private theorem finset_sum_modEq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem ofDigits_eq_sum_range (b : ℕ) (D : List ℕ) :
    Nat.ofDigits b D = ∑ i ∈ Finset.range D.length, D.getD i 0 * b ^ i := by
  induction D with
  | nil => simp
  | cons a D ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ',
      ← mul_assoc, Finset.mul_sum]
    ring_nf

private theorem odd_pal_ofDigits_pair (b m : ℕ) {D : List ℕ} (pal : D.Palindrome)
    (hlen : D.length = 2 * m + 1) :
    (Nat.ofDigits b D : ℤ) =
      (∑ k ∈ Finset.range m,
        (D.getD k 0 : ℤ) * ((b : ℤ) ^ k + (b : ℤ) ^ (2 * m - k))) +
      (D.getD m 0 : ℤ) * (b : ℤ) ^ m := by
  have h1 := ofDigits_eq_sum_range b D
  rw [hlen] at h1
  have hcast : (Nat.ofDigits b D : ℤ) =
      ∑ i ∈ Finset.range (2 * m + 1), (D.getD i 0 : ℤ) * (b : ℤ) ^ i := by
    exact_mod_cast h1
  have hsplit : 2 * m + 1 = (m + 1) + m := by omega
  rw [hcast, hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  have hsecond :
      ∑ i ∈ Finset.range m, (D.getD (m + 1 + i) 0 : ℤ) * (b : ℤ) ^ (m + 1 + i) =
        ∑ k ∈ Finset.range m, (D.getD k 0 : ℤ) * (b : ℤ) ^ (2 * m - k) := by
    rw [← Finset.sum_range_reflect (fun k => (D.getD k 0 : ℤ) * (b : ℤ) ^ (2 * m - k)) m]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hidx : 2 * m - (m - 1 - i) = m + 1 + i := by omega
    have hmir := mirror_getD pal (i := m - 1 - i) (j := m + 1 + i) (by omega)
    rw [hidx, hmir]
  rw [hsecond]
  have hpair :
      (∑ k ∈ Finset.range m, (D.getD k 0 : ℤ) * (b : ℤ) ^ k) +
        (∑ k ∈ Finset.range m, (D.getD k 0 : ℤ) * (b : ℤ) ^ (2 * m - k)) =
      ∑ k ∈ Finset.range m, (D.getD k 0 : ℤ) * ((b : ℤ) ^ k + (b : ℤ) ^ (2 * m - k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

theorem checked_odd_pal_mod_sq {n b : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b)
    (hodd : Odd (digitLen n b)) (pal : (Nat.digits b ((b + 1) ^ n)).Palindrome) :
    OddPalModSqCheck n b := by
  set D := Nat.digits b ((b + 1) ^ n)
  set m := digitLen n b / 2
  have hlen : D.length = 2 * m + 1 := by
    obtain ⟨r, hr⟩ := hodd
    change D.length = 2 * r + 1 at hr
    have hm : m = r := by
      change D.length / 2 = r
      omega
    omega
  have hval : (Nat.ofDigits b D : ℤ) = ((b + 1 : ℤ) ^ n) := by
    have h := Nat.ofDigits_digits b ((b + 1) ^ n)
    exact_mod_cast h
  have hdvd : ((b + 1 : ℤ) ^ 2) ∣ (Nat.ofDigits b D : ℤ) := by
    rw [hval]
    exact pow_dvd_pow (b + 1 : ℤ) hn
  have hpair := odd_pal_ofDigits_pair b m pal hlen
  set x : ℤ := (b : ℤ) + 1
  have hbx : (b : ℤ) = x - 1 := by simp [x]
  have hterm : ∀ k ∈ Finset.range m,
      (D.getD k 0 : ℤ) * ((b : ℤ) ^ k + (b : ℤ) ^ (2 * m - k)) ≡
        (2 * ((-1 : ℤ) ^ k * (D.getD k 0 : ℤ))) * (1 - (m : ℤ) * x) [ZMOD x ^ 2] := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [hbx]
    have h1 := sub_one_pow_mod_sq x k
    have h2 := sub_one_pow_mod_sq x (2 * m - k)
    have hsum := h1.add h2
    have hsign : (-1 : ℤ) ^ (2 * m - k) = (-1 : ℤ) ^ k := by
      have hpar : 2 * m - k + k = 2 * m := by omega
      have hmul : (-1 : ℤ) ^ (2 * m - k) * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, hpar, pow_mul]
        norm_num
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℤ) ^ (2 * m - k)
            = (-1 : ℤ) ^ (2 * m - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (2 * m - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
        _ = (-1 : ℤ) ^ k := by rw [hmul, one_mul]
    have hcast_sub : ((2 * m - k : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) := by omega
    have hsimp :
        (-1 : ℤ) ^ k * (1 - (k : ℤ) * x) +
          (-1 : ℤ) ^ (2 * m - k) * (1 - ((2 * m - k : ℕ) : ℤ) * x) =
        2 * (-1 : ℤ) ^ k * (1 - (m : ℤ) * x) := by
      rw [hsign, hcast_sub]
      ring
    rw [hsimp] at hsum
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum.mul_left (D.getD k 0 : ℤ)
  have hmid :
      (D.getD m 0 : ℤ) * (b : ℤ) ^ m ≡
        ((-1 : ℤ) ^ m * (D.getD m 0 : ℤ)) * (1 - (m : ℤ) * x) [ZMOD x ^ 2] := by
    rw [hbx]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (sub_one_pow_mod_sq x m).mul_left (D.getD m 0 : ℤ)
  set altSum : ℤ :=
    2 * (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (D.getD k 0 : ℤ)) +
    (-1 : ℤ) ^ m * (D.getD m 0 : ℤ)
  have hsum_mod :
      (Nat.ofDigits b D : ℤ) ≡ altSum * (1 - (m : ℤ) * x) [ZMOD x ^ 2] := by
    rw [hpair]
    have hs := (finset_sum_modEq (Finset.range m) _ _ _ (fun k hk => hterm k hk)).add hmid
    have hfactor :
        (∑ k ∈ Finset.range m, 2 * ((-1 : ℤ) ^ k * (D.getD k 0 : ℤ)) * (1 - (m : ℤ) * x)) +
          (-1 : ℤ) ^ m * (D.getD m 0 : ℤ) * (1 - (m : ℤ) * x) =
        altSum * (1 - (m : ℤ) * x) := by
      simp only [altSum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rwa [hfactor] at hs
  have hzero : (Nat.ofDigits b D : ℤ) ≡ 0 [ZMOD x ^ 2] :=
    Int.modEq_zero_iff_dvd.mpr hdvd
  have hmul_zero : altSum * (1 - (m : ℤ) * x) ≡ 0 [ZMOD x ^ 2] :=
    hsum_mod.symm.trans hzero
  have hunit : altSum * (1 - (m : ℤ) * x) * (1 + (m : ℤ) * x) ≡ altSum [ZMOD x ^ 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨altSum * (m : ℤ) ^ 2, ?_⟩
    ring
  have halt_zero : altSum ≡ 0 [ZMOD x ^ 2] :=
    hunit.symm.trans (by simpa using hmul_zero.mul_right (1 + (m : ℤ) * x))
  exact Int.modEq_zero_iff_dvd.mp halt_zero

private theorem base_pow_pred_le {n b : ℕ} (hb : 1 < b) (hlen : 1 ≤ digitLen n b) :
    b ^ (digitLen n b - 1) ≤ (b + 1) ^ n := by
  have hpos_val : (b + 1) ^ n ≠ 0 := by positivity
  have h1 : b ^ digitLen n b ≤ b * (b + 1) ^ n :=
    Nat.base_pow_length_digits_le b ((b + 1) ^ n) hb hpos_val
  have h2 : b * b ^ (digitLen n b - 1) ≤ b * (b + 1) ^ n := by
    rwa [← pow_succ', Nat.sub_add_cancel hlen]
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

theorem log_lower_bound {n b : ℕ} (hn : 1 ≤ n) (hb : 3 ≤ b) (hlen : n + 1 < digitLen n b) :
    ((digitLen n b - 1 - n : ℕ) : ℝ) * (b : ℝ) * Real.log (b : ℝ) < (n : ℝ) := by
  have hpow : b ^ (digitLen n b - 1) ≤ (b + 1) ^ n :=
    base_pow_pred_le (by omega) (by omega)
  set k := digitLen n b - 1 - n
  have hdecomp : digitLen n b - 1 = n + k := by omega
  rw [hdecomp, pow_add] at hpow
  have hbr : (0 : ℝ) < (b : ℝ) := by positivity
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hpow_r : (b : ℝ) ^ n * (b : ℝ) ^ k ≤ ((b : ℝ) + 1) ^ n := by
    exact_mod_cast hpow
  have hdiv : (b : ℝ) ^ k ≤ (1 / (b : ℝ) + 1) ^ n := by
    have h1 : (b : ℝ) ^ k ≤ ((b : ℝ) + 1) ^ n / (b : ℝ) ^ n :=
      (le_div_iff₀ hbn).2 (by linarith)
    have h2 : ((b : ℝ) + 1) / (b : ℝ) = 1 / (b : ℝ) + 1 := by
      rw [add_div, div_self hbr.ne', add_comm]
    rwa [← div_pow, h2] at h1
  have hexp_lt : (1 / (b : ℝ) + 1) < Real.exp (1 / (b : ℝ)) :=
    Real.add_one_lt_exp (by positivity)
  have hexp_pow : (1 / (b : ℝ) + 1) ^ n < Real.exp ((n : ℝ) / (b : ℝ)) := by
    rw [div_eq_mul_inv (n : ℝ), Real.exp_nat_mul]
    simpa [one_div] using pow_lt_pow_left₀ hexp_lt (by positivity) (by omega)
  have hbk_lt : (b : ℝ) ^ k < Real.exp ((n : ℝ) / (b : ℝ)) := lt_of_le_of_lt hdiv hexp_pow
  have hlog := Real.log_lt_log (by positivity) hbk_lt
  rw [Real.log_pow, Real.log_exp] at hlog
  have hmul := (lt_div_iff₀ hbr).mp hlog
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_odd_overflow {n b : ℕ} (hlo : 13 ≤ n) (hhi : n ≤ 24)
    (hb : 3 ≤ b) (hbn : b < n) (hlen : n + 1 < digitLen n b) (hodd : Odd (digitLen n b)) :
    ¬ (Nat.digits b ((b + 1) ^ n)).Palindrome := by
  have table : ∀ i : Fin 25, ∀ j : Fin 24,
      13 ≤ i.val → 3 ≤ j.val → j.val < i.val →
      j.val ^ (i.val + 1) ≤ (j.val + 1) ^ i.val →
      (Nat.digits j.val ((j.val + 1) ^ i.val)).length % 2 = 1 →
      (Nat.digits j.val ((j.val + 1) ^ i.val)).reverse ≠
        Nat.digits j.val ((j.val + 1) ^ i.val) := by
    decide +kernel
  have hpow : b ^ (n + 1) ≤ (b + 1) ^ n :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : n + 1 ≤ digitLen n b - 1))
      (base_pow_pred_le (by omega) (by omega))
  have hmod2 : (Nat.digits b ((b + 1) ^ n)).length % 2 = 1 := by
    obtain ⟨r, hr⟩ := hodd
    change (Nat.digits b ((b + 1) ^ n)).length = 2 * r + 1 at hr
    omega
  exact fun hpal => table ⟨n, by omega⟩ ⟨b, by omega⟩ hlo hb hbn hpow hmod2 hpal.reverse_eq

/-- Even-exponent branch (`25 ≤ n`, `Even n`), where odd digit length forces `n + 2 < digitLen n b`
and hence `2 * b * log b < n`, together with `OuterThreeCheck` and `OddPalModSqCheck`. -/
def H1 : Prop :=
  ∀ n b : ℕ, 25 ≤ n → Even n → 3 ≤ b → b < n →
    n + 2 < digitLen n b → Odd (digitLen n b) →
    2 * (b : ℝ) * Real.log (b : ℝ) < (n : ℝ) →
    OuterThreeCheck n b → OddPalModSqCheck n b →
    ¬ (Nat.digits b ((b + 1) ^ n)).Palindrome

/-- Odd-exponent branch (`25 ≤ n`, `Odd n`, `b * log b < n`), carrying the 3-digit outer prefix
constraint and the `(b + 1)^2` alternating-sum divisibility constraint. -/
def H2 : Prop :=
  ∀ n b : ℕ, 25 ≤ n → Odd n → 3 ≤ b → b < n →
    n + 1 < digitLen n b → Odd (digitLen n b) →
    (b : ℝ) * Real.log (b : ℝ) < (n : ℝ) →
    OuterThreeCheck n b → OddPalModSqCheck n b →
    ¬ (Nat.digits b ((b + 1) ^ n)).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a367857_R1_H2_R1.H2 := by
  intro heven_n hodd_n n b hn hb hbn hlen hodd_L houter hpal
  change n + 1 < digitLen n b at hlen
  change Odd (digitLen n b) at hodd_L
  change (Nat.digits b ((b + 1) ^ n)).Palindrome at hpal
  by_cases hsmall : n ≤ 24
  · exact small_odd_overflow hn hsmall hb hbn hlen hodd_L hpal
  have hn25 : 25 ≤ n := by omega
  have h3 := checked_third_digit (by omega : 2 ≤ b) (by omega : 3 ≤ digitLen n b) hpal
  have houter3 : OuterThreeCheck n b := ⟨houter.1, houter.2, h3⟩
  have hmod := checked_odd_pal_mod_sq (by omega : 2 ≤ n) (by omega : 2 ≤ b) hodd_L hpal
  have hlog := log_lower_bound (by omega : 1 ≤ n) hb hlen
  have hblog_pos : 0 < (b : ℝ) * Real.log (b : ℝ) := by
    have h1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    exact mul_pos (by positivity) (Real.log_pos h1)
  rcases Nat.even_or_odd n with hne | hno
  · have hlen2 : n + 2 < digitLen n b := by
      obtain ⟨r, hr⟩ := hodd_L
      obtain ⟨s, hs⟩ := hne
      omega
    have hk2 : (2 : ℝ) ≤ ((digitLen n b - 1 - n : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ digitLen n b - 1 - n by omega)
    have hlog2 : 2 * (b : ℝ) * Real.log (b : ℝ) < (n : ℝ) := by nlinarith
    exact heven_n n b hn25 hne hb hbn hlen2 hodd_L hlog2 houter3 hmod hpal
  · have hk1 : (1 : ℝ) ≤ ((digitLen n b - 1 - n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ digitLen n b - 1 - n by omega)
    have hlog1 : (b : ℝ) * Real.log (b : ℝ) < (n : ℝ) := by nlinarith
    exact hodd_n n b hn25 hno hb hbn hlen hodd_L hlog1 houter3 hmod hpal

end OMA.R_oeis_a367857_R1_H2_R1_H2_R1
