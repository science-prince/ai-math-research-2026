import OMAReductions.R_oeis_a351871_R1_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Linearized majorant contraction reduction for mixed A351871 gcd periodicity

At each step `(a, b) ↦ (b, g + (a + b) / g)` with `g = gcd(a, b)`, the smaller
factor `d = min(g, (a + b) / g)` satisfies the exact identity
`d * c = d^2 + a + b`, or equivalently `c = (a + b) / d + d` in `ℚ`.

Tracking this identity along a window of length `k` from index `n` yields the
exact linear-affine majorant
`a (n + k) ≤ α k * max (a n) (a (n + 1)) + β k`,
where `α` and `β` depend only on the factor sequence `d`.

This splits `OMA.R_oeis_a351871_R1_H2_R1.H1` (eventual periodicity of the adjacent
gcd word on every positive mixed orbit) into two independent hypotheses:
1. `H1`: the smaller factors `d_n` are bounded along every positive mixed orbit
   (bounding the additive error `β` on fixed-length windows).
2. `H2`: every positive mixed orbit has a uniform horizon `L` within which the
   homogeneous majorant `α` contracts to at most `1/2` on two consecutive
   indices.

Conversely, `exact_from_bounded_returns` shows that the bounded-returns branch
`OMA.R_oeis_a351871_R1.H2` implies both `H1` and `H2` (via an elementary
exponential decay of `α / a` with rate `(M - 1) / M < 1`).
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H1_R1

open OMA.S_oeis_a351871

private def smallFactor (x y n : ℕ) : ℕ :=
  let a := term x y n
  let b := term x y (n + 1)
  let g := a.gcd b
  min g ((a + b) / g)

private def linAlpha (d : ℕ → ℕ) (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | k + 2 => (linAlpha d n k + linAlpha d n (k + 1)) / (d (n + k) : ℚ)

private def linBeta (d : ℕ → ℕ) (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | k + 2 => (linBeta d n k + linBeta d n (k + 1)) / (d (n + k) : ℚ) + (d (n + k) : ℚ)

private def W (x y n : ℕ) : ℕ := max (term x y n) (term x y (n + 1))

private theorem term_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < term x y n ∧ 0 < term x y (n + 1) := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change 0 < (st x y n).1.gcd (st x y n).2 +
      ((st x y n).1 + (st x y n).2) / (st x y n).1.gcd (st x y n).2
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem smallFactor_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < smallFactor x y n := by
  obtain ⟨ha, hb⟩ := term_pos hx hy n
  let a := term x y n
  let b := term x y (n + 1)
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hle : g ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hq : 0 < (a + b) / g := Nat.div_pos (by omega) hg
  exact lt_min hg hq

private theorem smallFactor_rec_nat (x y n : ℕ) :
    smallFactor x y n * term x y (n + 2) =
      smallFactor x y n ^ 2 + term x y n + term x y (n + 1) := by
  let a := term x y n
  let b := term x y (n + 1)
  let g := a.gcd b
  let q := (a + b) / g
  have hmul : g * q = a + b :=
    Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hc : term x y (n + 2) = g + q := rfl
  change min g q * term x y (n + 2) = min g q ^ 2 + a + b
  rw [hc]
  rcases le_total g q with h | h
  · rw [min_eq_left h]
    calc
      g * (g + q) = g ^ 2 + g * q := by ring
      _ = g ^ 2 + a + b := by omega
  · rw [min_eq_right h]
    calc
      q * (g + q) = q ^ 2 + g * q := by ring
      _ = q ^ 2 + a + b := by omega

private theorem smallFactor_rec_rat {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    (term x y (n + 2) : ℚ) =
      ((term x y n : ℚ) + (term x y (n + 1) : ℚ)) / (smallFactor x y n : ℚ) +
        (smallFactor x y n : ℚ) := by
  have hd : (smallFactor x y n : ℚ) ≠ 0 := by
    exact_mod_cast (smallFactor_pos hx hy n).ne'
  have hnat : (smallFactor x y n : ℚ) * (term x y (n + 2) : ℚ) =
      (smallFactor x y n : ℚ) ^ 2 + (term x y n : ℚ) + (term x y (n + 1) : ℚ) := by
    exact_mod_cast smallFactor_rec_nat x y n
  field_simp [hd]
  linarith

private theorem linear_majorant {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n k : ℕ) :
    (term x y (n + k) : ℚ) ≤
      linAlpha (smallFactor x y) n k * (W x y n : ℚ) + linBeta (smallFactor x y) n k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [linAlpha, linBeta, one_mul, add_zero]
    exact_mod_cast le_max_left (term x y n) (term x y (n + 1))
  | one =>
    simp only [linAlpha, linBeta, one_mul, add_zero]
    exact_mod_cast le_max_right (term x y n) (term x y (n + 1))
  | more k ih0 ih1 =>
    have hd_pos : (0 : ℚ) < (smallFactor x y (n + k) : ℚ) := by
      exact_mod_cast smallFactor_pos hx hy (n + k)
    have hrec := smallFactor_rec_rat hx hy (n + k)
    have hidx1 : n + k + 1 = n + (k + 1) := by omega
    have hidx2 : n + k + 2 = n + (k + 2) := by omega
    rw [hidx1, hidx2] at hrec
    rw [hrec, linAlpha, linBeta]
    have hsum : (term x y (n + k) : ℚ) + (term x y (n + (k + 1)) : ℚ) ≤
        (linAlpha (smallFactor x y) n k + linAlpha (smallFactor x y) n (k + 1)) * (W x y n : ℚ) +
          (linBeta (smallFactor x y) n k + linBeta (smallFactor x y) n (k + 1)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum hd_pos.le
    calc
      ((term x y (n + k) : ℚ) + (term x y (n + (k + 1)) : ℚ)) / (smallFactor x y (n + k) : ℚ) +
          (smallFactor x y (n + k) : ℚ)
        ≤ ((linAlpha (smallFactor x y) n k + linAlpha (smallFactor x y) n (k + 1)) * (W x y n : ℚ) +
            (linBeta (smallFactor x y) n k + linBeta (smallFactor x y) n (k + 1))) /
              (smallFactor x y (n + k) : ℚ) + (smallFactor x y (n + k) : ℚ) := by
            linarith
      _ = (linAlpha (smallFactor x y) n k + linAlpha (smallFactor x y) n (k + 1)) /
            (smallFactor x y (n + k) : ℚ) * (W x y n : ℚ) +
          ((linBeta (smallFactor x y) n k + linBeta (smallFactor x y) n (k + 1)) /
            (smallFactor x y (n + k) : ℚ) + (smallFactor x y (n + k) : ℚ)) := by
            ring

private theorem linAlpha_unique {d : ℕ → ℕ} {n : ℕ} {α : ℕ → ℚ}
    (h0 : α 0 = 1) (h1 : α 1 = 1)
    (hrec : ∀ j, α (j + 2) = (α j + α (j + 1)) / (d (n + j) : ℚ)) :
    ∀ k, α k = linAlpha d n k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih0 ih1 =>
    rw [hrec k, linAlpha, ih0, ih1]

private theorem linBeta_nonneg (d : ℕ → ℕ) (n k : ℕ) :
    0 ≤ linBeta d n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [linBeta]
  | one => simp [linBeta]
  | more k ih0 ih1 =>
    rw [linBeta]
    have hd : (0 : ℚ) ≤ (d (n + k) : ℚ) := Nat.cast_nonneg _
    positivity

private theorem linBeta_le_bound {d : ℕ → ℕ} {D : ℕ}
    (hpos : ∀ i, 0 < d i) (hbd : ∀ i, d i ≤ D) (n k : ℕ) :
    linBeta d n k ≤ (D : ℚ) * (2 : ℚ) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [linBeta, pow_zero, mul_one]
    exact Nat.cast_nonneg D
  | one =>
    simp only [linBeta, pow_one]
    have hD : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    linarith
  | more k ih0 ih1 =>
    rw [linBeta]
    have hd1 : (1 : ℚ) ≤ (d (n + k) : ℚ) := by exact_mod_cast hpos (n + k)
    have hdD : (d (n + k) : ℚ) ≤ (D : ℚ) := by exact_mod_cast hbd (n + k)
    have hnn : 0 ≤ linBeta d n k + linBeta d n (k + 1) :=
      add_nonneg (linBeta_nonneg d n k) (linBeta_nonneg d n (k + 1))
    have hdiv : (linBeta d n k + linBeta d n (k + 1)) / (d (n + k) : ℚ) ≤
        linBeta d n k + linBeta d n (k + 1) :=
      div_le_self hnn hd1
    have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    have hD : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have hstep : (D : ℚ) * (2 : ℚ) ^ k + (D : ℚ) * (2 : ℚ) ^ (k + 1) + (D : ℚ) ≤
        (D : ℚ) * (2 : ℚ) ^ (k + 2) := by
      have h1 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by ring
      have h2 : (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k := by ring
      rw [h1, h2]
      nlinarith
    linarith

private theorem well_ordering_visit {f : ℕ → ℕ} {N B : ℕ}
    (descent : ∀ n ≥ N, B < f n → ∃ k ≥ 1, f (n + k) < f n) :
    ∀ M : ℕ, ∃ n ≥ M, f n ≤ B := by
  classical
  intro M
  let M' := max M N
  have hex : ∃ v : ℕ, ∃ n ≥ M', f n = v := ⟨f M', M', le_rfl, rfl⟩
  let v := Nat.find hex
  obtain ⟨n₀, hn₀, hfn₀⟩ := Nat.find_spec hex
  have hle : f n₀ ≤ B := by
    by_contra! hgt
    obtain ⟨k, hk, hlt⟩ := descent n₀ (le_trans (le_max_right M N) hn₀) hgt
    have hmin : v ≤ f (n₀ + k) := Nat.find_min' hex ⟨n₀ + k, by omega, rfl⟩
    omega
  exact ⟨n₀, le_trans (le_max_left M N) hn₀, hle⟩

private theorem bounded_of_eventually_periodic {f : ℕ → ℕ} {N P : ℕ} (hP : 0 < P)
    (hper : ∀ n ≥ N, f (n + P) = f n) : ∃ M : ℕ, ∀ n : ℕ, f n ≤ M := by
  have hfin : ∀ k : ℕ, ∃ M : ℕ, ∀ i ≤ k, f i ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨f 0, fun i hi => by rw [Nat.le_zero.mp hi]⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (f (k + 1)), fun i hi => ?_⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_max_right _ _
      · exact le_trans (hM i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
  obtain ⟨M, hM⟩ := hfin (N + P)
  refine ⟨M, fun n => ?_⟩
  by_cases hn : n ≤ N + P
  · exact hM n hn
  · have hshift : ∀ t : ℕ, ∀ m ≥ N, f (m + t * P) = f m := by
      intro t
      induction t with
      | zero => intro m _; simp
      | succ t ih =>
        intro m hm
        rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih m hm]
    let q := (n - N) / P
    let r := (n - N) % P
    have hr : r < P := Nat.mod_lt (n - N) hP
    have heq : n = (N + r) + q * P := by
      have hdiv := Nat.div_add_mod (n - N) P
      have : q * P + r = n - N := by
        dsimp [q, r]
        linarith [Nat.mul_comm P ((n - N) / P)]
      omega
    rw [heq, hshift q (N + r) (by omega)]
    exact hM (N + r) (by omega)

/-- Along every positive mixed orbit, the smaller factor `min(g_n, (a_n + a_{n+1}) / g_n)` is bounded. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
  ∃ D : ℕ, ∀ n : ℕ,
    min ((term x y n).gcd (term x y (n + 1)))
      ((term x y n + term x y (n + 1)) / (term x y n).gcd (term x y (n + 1))) ≤ D

/-- Along every positive mixed orbit, there is a tail index `N` and a uniform horizon `L`
such that from every `n ≥ N`, the homogeneous linearized majorant drops to at most `1/2`
at two consecutive indices within `L` steps. -/
def H2 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
  ∃ N L : ℕ, ∀ n ≥ N, ∀ α : ℕ → ℚ, α 0 = 1 → α 1 = 1 →
    (∀ j, α (j + 2) = (α j + α (j + 1)) /
      ((min ((term x y (n + j)).gcd (term x y (n + j + 1)))
        ((term x y (n + j) + term x y (n + j + 1)) /
          (term x y (n + j)).gcd (term x y (n + j + 1))) : ℕ) : ℚ)) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ α k ≤ (1 : ℚ) / 2 ∧ α (k + 1) ≤ (1 : ℚ) / 2

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1.H1 := by
  intro hbd hcon x y hx hy hmix
  obtain ⟨D, hD⟩ := hbd x y hx hy hmix
  obtain ⟨N, L, hL⟩ := hcon x y hx hy hmix
  let B : ℕ := 2 * D * 2 ^ (L + 1) + 1
  have hpos : ∀ i, 0 < smallFactor x y i := smallFactor_pos hx hy
  have hdescent : ∀ n ≥ N, B < W x y n → ∃ k ≥ 1, W x y (n + k) < W x y n := by
    intro n hn hgt
    obtain ⟨k, hk1, hkL, hα0, hα1⟩ := hL n hn (linAlpha (smallFactor x y) n) rfl rfl (fun _ => rfl)
    refine ⟨k, hk1, ?_⟩
    have hm0 := linear_majorant hx hy n k
    have hm1 := linear_majorant hx hy n (k + 1)
    have hβ0 : linBeta (smallFactor x y) n k ≤ (D : ℚ) * (2 : ℚ) ^ (L + 1) := by
      have h1 := linBeta_le_bound hpos hD n k
      have h2 : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ (L + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      have hD0 : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
      nlinarith
    have hβ1 : linBeta (smallFactor x y) n (k + 1) ≤ (D : ℚ) * (2 : ℚ) ^ (L + 1) := by
      have h1 := linBeta_le_bound hpos hD n (k + 1)
      have h2 : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ (L + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      have hD0 : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
      nlinarith
    have hW0 : (0 : ℚ) ≤ (W x y n : ℚ) := Nat.cast_nonneg _
    have hB : (2 : ℚ) * (D : ℚ) * (2 : ℚ) ^ (L + 1) + 1 < (W x y n : ℚ) := by
      have hcast : ((2 * D * 2 ^ (L + 1) + 1 : ℕ) : ℚ) < (W x y n : ℚ) := by
        exact_mod_cast hgt
      push_cast at hcast
      exact hcast
    have ha0 : (term x y (n + k) : ℚ) < (W x y n : ℚ) := by
      nlinarith
    have ha1 : (term x y (n + k + 1) : ℚ) < (W x y n : ℚ) := by
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx] at hm1
      nlinarith
    have ha0' : term x y (n + k) < W x y n := by exact_mod_cast ha0
    have ha1' : term x y (n + k + 1) < W x y n := by exact_mod_cast ha1
    exact max_lt ha0' ha1'
  have hvisits : ∀ M, ∃ n ≥ M, term x y n ≤ B := by
    intro M
    obtain ⟨n, hn, hWn⟩ := well_ordering_visit hdescent M
    exact ⟨n, hn, le_trans (le_max_left _ _) hWn⟩
  obtain ⟨N₀, P, hP, hper⟩ := OMA.R_oeis_a351871_R1.cycle_of_bounded_visits x y B hvisits
  refine ⟨N₀, P, hP, fun n => ?_⟩
  dsimp only
  rw [show N₀ + (n + P) = (N₀ + n) + P by omega,
      show N₀ + n + P + 1 = (N₀ + n + 1) + P by omega,
      hper (N₀ + n) (by omega), hper (N₀ + n + 1) (by omega)]

/-- Conversely, the mixed bounded-returns target `OMA.R_oeis_a351871_R1.H2` implies
both `H1` and `H2`. In particular, neither hypothesis is stronger than the mixed
branch of Gerbicz's conjecture. -/
theorem exact_from_bounded_returns (h : OMA.R_oeis_a351871_R1.H2) : H1 ∧ H2 := by
  have hbdd (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hmix : ¬ (Odd x ∧ Odd y)) :
      ∃ M : ℕ, 2 ≤ M ∧ ∀ n : ℕ, term x y n ≤ M := by
    obtain ⟨B, hB⟩ := h x y hx hy hmix
    obtain ⟨N, P, hP, hper⟩ := OMA.R_oeis_a351871_R1.cycle_of_bounded_visits x y B hB
    obtain ⟨M, hM⟩ := bounded_of_eventually_periodic hP hper
    exact ⟨max M 2, le_max_right _ _, fun n => le_trans (hM n) (le_max_left _ _)⟩
  constructor
  · intro x y hx hy hmix
    obtain ⟨M, _, hM⟩ := hbdd x y hx hy hmix
    refine ⟨M, fun n => ?_⟩
    have ha : 0 < term x y n := (term_pos hx hy n).1
    have hg : (term x y n).gcd (term x y (n + 1)) ≤ term x y n :=
      Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
    exact le_trans (min_le_left _ _) (le_trans hg (hM n))
  · intro x y hx hy hmix
    obtain ⟨M, hM2, hM⟩ := hbdd x y hx hy hmix
    let θ : ℚ := ((M : ℚ) - 1) / (M : ℚ)
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]
      have : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : 1 ≤ M)
      exact div_nonneg (by linarith) hMpos.le
    have hθ_lt : θ < 1 := by
      dsimp [θ]
      rw [div_lt_one hMpos]
      linarith
    have htarget_pos : (0 : ℚ) < 1 / (2 * (M : ℚ)) := by positivity
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one htarget_pos hθ_lt
    let m' := max m 1
    have hm' : θ ^ m' < 1 / (2 * (M : ℚ)) :=
      lt_of_le_of_lt (pow_le_pow_of_le_one hθ_nn hθ_lt.le (le_max_left m 1)) hm
    have hm'_le : (M : ℚ) * θ ^ m' ≤ (1 : ℚ) / 2 := by
      have h1 : (M : ℚ) * θ ^ m' < (M : ℚ) * (1 / (2 * (M : ℚ))) :=
        mul_lt_mul_of_pos_left hm' hMpos
      have h2 : (M : ℚ) * (1 / (2 * (M : ℚ))) = (1 : ℚ) / 2 := by
        field_simp [hMpos.ne']
      linarith
    refine ⟨0, 2 * m', fun n _ α hα0 hα1 hαrec => ?_⟩
    have hαeq : ∀ k, α k = linAlpha (smallFactor x y) n k :=
      linAlpha_unique hα0 hα1 hαrec
    have hstep : ∀ i : ℕ,
        ((term x y i : ℚ) + (term x y (i + 1) : ℚ)) / (smallFactor x y i : ℚ) ≤
          θ * (term x y (i + 2) : ℚ) := by
      intro i
      have hrec := smallFactor_rec_rat hx hy i
      have hd1 : (1 : ℚ) ≤ (smallFactor x y i : ℚ) := by exact_mod_cast smallFactor_pos hx hy i
      have haM : (term x y (i + 2) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM (i + 2)
      have h1 : (term x y (i + 2) : ℚ) / (M : ℚ) ≤ 1 := (div_le_one hMpos).mpr haM
      have h2 : θ * (term x y (i + 2) : ℚ) =
          (term x y (i + 2) : ℚ) - (term x y (i + 2) : ℚ) / (M : ℚ) := by
        dsimp [θ]
        field_simp [hMpos.ne']
      linarith
    have hdecay : ∀ j : ℕ,
        linAlpha (smallFactor x y) n (2 * j) ≤ θ ^ j * (term x y (n + 2 * j) : ℚ) ∧
        linAlpha (smallFactor x y) n (2 * j + 1) ≤ θ ^ j * (term x y (n + (2 * j + 1)) : ℚ) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul, linAlpha]
        exact ⟨by exact_mod_cast (term_pos hx hy n).1, by exact_mod_cast (term_pos hx hy n).2⟩
      | succ j ih =>
        have hstep0 := hstep (n + 2 * j)
        have hidx01 : n + 2 * j + 1 = n + (2 * j + 1) := by omega
        have hidx02 : n + 2 * j + 2 = n + (2 * (j + 1)) := by omega
        rw [hidx01, hidx02] at hstep0
        have hd0 : (0 : ℚ) < (smallFactor x y (n + 2 * j) : ℚ) := by
          exact_mod_cast smallFactor_pos hx hy (n + 2 * j)
        have hα0 : linAlpha (smallFactor x y) n (2 * (j + 1)) ≤
            θ ^ (j + 1) * (term x y (n + 2 * (j + 1)) : ℚ) := by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega, linAlpha]
          have hsum : linAlpha (smallFactor x y) n (2 * j) +
              linAlpha (smallFactor x y) n (2 * j + 1) ≤
              θ ^ j * ((term x y (n + 2 * j) : ℚ) + (term x y (n + (2 * j + 1)) : ℚ)) := by
            linarith [ih.1, ih.2]
          have hdiv := div_le_div_of_nonneg_right hsum hd0.le
          have hθj : 0 ≤ θ ^ j := pow_nonneg hθ_nn j
          calc
            (linAlpha (smallFactor x y) n (2 * j) + linAlpha (smallFactor x y) n (2 * j + 1)) /
                (smallFactor x y (n + 2 * j) : ℚ)
              ≤ θ ^ j * (((term x y (n + 2 * j) : ℚ) + (term x y (n + (2 * j + 1)) : ℚ)) /
                  (smallFactor x y (n + 2 * j) : ℚ)) := by
                simpa [mul_div_assoc] using hdiv
            _ ≤ θ ^ j * (θ * (term x y (n + 2 * (j + 1)) : ℚ)) :=
                mul_le_mul_of_nonneg_left hstep0 hθj
            _ = θ ^ (j + 1) * (term x y (n + 2 * (j + 1)) : ℚ) := by
                rw [pow_succ]; ring
        have hstep1 := hstep (n + (2 * j + 1))
        have hidx11 : n + (2 * j + 1) + 1 = n + 2 * (j + 1) := by omega
        have hidx12 : n + (2 * j + 1) + 2 = n + (2 * (j + 1) + 1) := by omega
        rw [hidx11, hidx12] at hstep1
        have hd1 : (0 : ℚ) < (smallFactor x y (n + (2 * j + 1)) : ℚ) := by
          exact_mod_cast smallFactor_pos hx hy (n + (2 * j + 1))
        have hα0_weak : linAlpha (smallFactor x y) n (2 * (j + 1)) ≤
            θ ^ j * (term x y (n + 2 * (j + 1)) : ℚ) := by
          have hpow : θ ^ (j + 1) ≤ θ ^ j := by
            rw [pow_succ]
            nlinarith [pow_nonneg hθ_nn j]
          have ha_nn : (0 : ℚ) ≤ (term x y (n + 2 * (j + 1)) : ℚ) := Nat.cast_nonneg _
          exact le_trans hα0 (mul_le_mul_of_nonneg_right hpow ha_nn)
        have hα1 : linAlpha (smallFactor x y) n (2 * (j + 1) + 1) ≤
            θ ^ (j + 1) * (term x y (n + (2 * (j + 1) + 1)) : ℚ) := by
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, linAlpha]
          have hsum : linAlpha (smallFactor x y) n (2 * j + 1) +
              linAlpha (smallFactor x y) n (2 * j + 1 + 1) ≤
              θ ^ j * ((term x y (n + (2 * j + 1)) : ℚ) + (term x y (n + 2 * (j + 1)) : ℚ)) := by
            have heq : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
            rw [heq]
            linarith [ih.2, hα0_weak]
          have hdiv := div_le_div_of_nonneg_right hsum hd1.le
          have hθj : 0 ≤ θ ^ j := pow_nonneg hθ_nn j
          calc
            (linAlpha (smallFactor x y) n (2 * j + 1) +
                linAlpha (smallFactor x y) n (2 * j + 1 + 1)) /
                (smallFactor x y (n + (2 * j + 1)) : ℚ)
              ≤ θ ^ j * (((term x y (n + (2 * j + 1)) : ℚ) +
                  (term x y (n + 2 * (j + 1)) : ℚ)) /
                  (smallFactor x y (n + (2 * j + 1)) : ℚ)) := by
                simpa [mul_div_assoc] using hdiv
            _ ≤ θ ^ j * (θ * (term x y (n + (2 * (j + 1) + 1)) : ℚ)) :=
                mul_le_mul_of_nonneg_left hstep1 hθj
            _ = θ ^ (j + 1) * (term x y (n + (2 * (j + 1) + 1)) : ℚ) := by
                rw [pow_succ]; ring
        exact ⟨hα0, hα1⟩
    obtain ⟨hd0, hd1⟩ := hdecay m'
    refine ⟨2 * m', by dsimp [m']; omega, le_rfl, ?_, ?_⟩
    · rw [hαeq (2 * m')]
      have ha0 : (term x y (n + 2 * m') : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM _
      have hθm : 0 ≤ θ ^ m' := pow_nonneg hθ_nn m'
      nlinarith
    · rw [hαeq (2 * m' + 1)]
      have ha1 : (term x y (n + (2 * m' + 1)) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM _
      have hθm : 0 ≤ θ ^ m' := pow_nonneg hθ_nn m'
      nlinarith

end OMA.R_oeis_a351871_R1_H2_R1_H1_R1
