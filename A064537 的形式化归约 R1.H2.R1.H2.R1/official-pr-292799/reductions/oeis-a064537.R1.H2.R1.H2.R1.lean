import OMAReductions.R_oeis_a064537_R1_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact 2-step 3-adic sieve, aperiodicity, and `(5/3)^k` Mahler scaling limit for A064537 (`n % 3 = 2`)

For `f(n) = 5*(n/3)` if `n % 3 = 1` and `5*(n/3) + 3` otherwise, this reduction of
`OMA.R_oeis_a064537_R1_H2_R1.H2` proves three structural properties for any large primitive
seed `n > 10^8` with `n % 3 = 2`:

1. **Exact 2-step 3-adic sieve**: seeds with `n % 9 = 2` stop at step 1, and seeds with
   `n % 27 = 17` or `n % 27 = 23` stop at step 2, leaving only `n % 27 ∈ {5, 14}` (first
   step `2 → 2` mod 3) and `n % 27 ∈ {8, 26}` (first step `2 → 1` mod 3).
2. **Aperiodicity**: surviving orbits are strictly increasing and their finite itineraries
   determine the starting value modulo `3^t`, so no surviving orbit has an eventually
   periodic mod-3 residue sequence (hence both `1 mod 3` and `2 mod 3` occur infinitely often).
3. **Mahler `(5/3)^k` scaling limit**: the rescaled orbit `u_k = (3/5)^k * f^[k] n` is
   strictly decreasing and bounded below by `n - 5/2 > 0`, converging to a positive real
   limit `α` such that for all `k : ℕ`,
   `1/2 < f^[k] n - α * (5/3)^k < 5/2` and
   `Int.fract ((α / 3) * (5/3)^k) ∈ (1/10, 9/10) \ {1/2}`.
-/

namespace A064537MahlerH2

private def step (n : ℕ) : ℕ :=
  if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3

private lemma step_gt {m : ℕ} (hm : 4 ≤ m) (_h0 : m % 3 ≠ 0) : m < step m := by
  unfold step
  split_ifs <;> omega

private lemma orbit_ge_four {n : ℕ} (hn : 4 ≤ n) (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ∀ k, 4 ≤ (step^[k]) n := by
  intro k
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_of_lt (lt_of_le_of_lt ih (step_gt ih (hsurv k)))

private lemma orbit_strictMono {n : ℕ} (hn : 4 ≤ n) (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    StrictMono (fun k => (step^[k]) n) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Function.iterate_succ_apply']
  exact step_gt (orbit_ge_four hn hsurv k) (hsurv k)

private lemma mod_three_mul_pow (a t : ℕ) :
    a % (3 * 3 ^ t) = 3 * (a / 3 % 3 ^ t) + a % 3 := by
  have ha : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
  have hq : a / 3 = 3 ^ t * (a / 3 / 3 ^ t) + a / 3 % 3 ^ t := (Nat.div_add_mod (a / 3) (3 ^ t)).symm
  have hltq : a / 3 % 3 ^ t < 3 ^ t := Nat.mod_lt _ (by positivity)
  have hlt : 3 * (a / 3 % 3 ^ t) + a % 3 < 3 * 3 ^ t := by omega
  have hrepr : a = (3 * 3 ^ t) * (a / 3 / 3 ^ t) + (3 * (a / 3 % 3 ^ t) + a % 3) := by linarith
  conv_lhs => rw [hrepr]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_three_of_same_itinerary :
    ∀ (t a b : ℕ),
      (∀ j < t, (step^[j]) a % 3 = (step^[j]) b % 3) →
      (∀ j < t, (step^[j]) a % 3 ≠ 0) →
      a % 3 ^ t = b % 3 ^ t
  | 0, a, b, _, _ => by simp [Nat.mod_one]
  | t + 1, a, b, hEq, hNe => by
    have h0Eq : a % 3 = b % 3 := by simpa using hEq 0 (Nat.zero_lt_succ t)
    have hstepEq : step a % 3 ^ t = step b % 3 ^ t := by
      apply mod_pow_three_of_same_itinerary t (step a) (step b)
      · intro j hj
        simpa only [← Function.iterate_succ_apply] using hEq (j + 1) (Nat.succ_lt_succ hj)
      · intro j hj
        simpa only [← Function.iterate_succ_apply] using hNe (j + 1) (Nat.succ_lt_succ hj)
    have hmul : (5 * (a / 3)) % 3 ^ t = (5 * (b / 3)) % 3 ^ t := by
      unfold step at hstepEq
      rw [h0Eq] at hstepEq
      by_cases h1 : b % 3 = 1
      · simpa [h1] using hstepEq
      · simp only [h1, ↓reduceIte] at hstepEq
        have hmodeq : 5 * (a / 3) + 3 ≡ 5 * (b / 3) + 3 [MOD 3 ^ t] := hstepEq
        exact Nat.ModEq.add_right_cancel' 3 hmodeq
    have hcop : Nat.Coprime (3 ^ t) 5 :=
      Nat.Coprime.pow_left t (by decide : Nat.Coprime 3 5)
    have hq : a / 3 % 3 ^ t = b / 3 % 3 ^ t := by
      have hmodeq : 5 * (a / 3) ≡ 5 * (b / 3) [MOD 3 ^ t] := hmul
      exact Nat.ModEq.cancel_left_of_coprime hcop hmodeq
    have hpow : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ']
    rw [hpow, mod_three_mul_pow a t, mod_three_mul_pow b t, hq, h0Eq]

private lemma not_eventually_periodic {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (step^[k + p]) n % 3 = (step^[k]) n % 3 := by
  rintro ⟨K, p, hp, hper⟩
  set a := (step^[K]) n
  set b := (step^[K + p]) n
  have hab : a < b := orbit_strictMono hn hsurv (by omega : K < K + p)
  have hlt : b < 3 ^ b := by
    have h2 : b < 2 ^ b := Nat.lt_two_pow_self
    have h23 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
    omega
  have hmod : a % 3 ^ b = b % 3 ^ b := by
    apply mod_pow_three_of_same_itinerary b a b
    · intro j _
      have h1 : (step^[j]) a = (step^[j + K]) n := by
        simp only [a, ← Function.iterate_add_apply]
      have h2 : (step^[j]) b = (step^[j + (K + p)]) n := by
        simp only [b, ← Function.iterate_add_apply]
      rw [h1, h2]
      have hidx : j + (K + p) = (j + K) + p := by omega
      rw [hidx, hper (j + K) (by omega)]
    · intro j _
      have h1 : (step^[j]) a = (step^[j + K]) n := by
        simp only [a, ← Function.iterate_add_apply]
      rw [h1]
      exact hsurv (j + K)
  rw [Nat.mod_eq_of_lt (lt_trans hab hlt), Nat.mod_eq_of_lt hlt] at hmod
  omega

private lemma exists_mod_eq_one {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (K : ℕ) :
    ∃ j ≥ K, (step^[j]) n % 3 = 1 := by
  by_contra h
  push Not at h
  apply not_eventually_periodic hn hsurv
  refine ⟨K, 1, by omega, fun k hk => ?_⟩
  have h1 : (step^[k]) n % 3 = 2 := by
    have hne0 := hsurv k
    have hne1 := h k hk
    omega
  have h2 : (step^[k + 1]) n % 3 = 2 := by
    have hne0 := hsurv (k + 1)
    have hne1 := h (k + 1) (by omega)
    omega
  rw [h1, h2]

private lemma exists_mod_eq_two {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (K : ℕ) :
    ∃ j ≥ K, (step^[j]) n % 3 = 2 := by
  by_contra h
  push Not at h
  apply not_eventually_periodic hn hsurv
  refine ⟨K, 1, by omega, fun k hk => ?_⟩
  have h1 : (step^[k]) n % 3 = 1 := by
    have hne0 := hsurv k
    have hne2 := h k hk
    omega
  have h2 : (step^[k + 1]) n % 3 = 1 := by
    have hne0 := hsurv (k + 1)
    have hne2 := h (k + 1) (by omega)
    omega
  rw [h1, h2]

private noncomputable def defect (m : ℕ) : ℝ :=
  if m % 3 = 1 then 1 else 1 / 5

private lemma step_real_eq {m : ℕ} (h0 : m % 3 ≠ 0) :
    (m : ℝ) - (3 / 5 : ℝ) * (step m : ℝ) = defect m := by
  unfold step defect
  by_cases h1 : m % 3 = 1
  · simp only [h1, ↓reduceIte]
    have hm : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m = 3 * (m / 3) + 1)
    push_cast
    linarith
  · simp only [h1, ↓reduceIte]
    have hm : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : m = 3 * (m / 3) + 2)
    push_cast
    linarith

private noncomputable def scaled (n k : ℕ) : ℝ :=
  (3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ)

private lemma scaled_diff {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (k : ℕ) :
    scaled n k - scaled n (k + 1) = (3 / 5 : ℝ) ^ k * defect ((step^[k]) n) := by
  unfold scaled
  rw [Function.iterate_succ_apply', pow_succ]
  have hstep := step_real_eq (hsurv k)
  calc (3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ) -
        (3 / 5 : ℝ) ^ k * (3 / 5 : ℝ) * (step ((step^[k]) n) : ℝ)
      = (3 / 5 : ℝ) ^ k * (((step^[k]) n : ℝ) - (3 / 5 : ℝ) * (step ((step^[k]) n) : ℝ)) := by ring
    _ = (3 / 5 : ℝ) ^ k * defect ((step^[k]) n) := by rw [hstep]

private lemma scaled_antitone {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    Antitone (scaled n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hd := scaled_diff hsurv k
  have hdef : 0 ≤ defect ((step^[k]) n) := by unfold defect; split_ifs <;> norm_num
  have hpow : 0 ≤ (3 / 5 : ℝ) ^ k := by positivity
  nlinarith

private lemma geom_sum_Ico (k m : ℕ) (hkm : k ≤ m) :
    ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j = (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ih, pow_succ]
    ring

private lemma scaled_sub_eq_sum {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0)
    {k m : ℕ} (hkm : k ≤ m) :
    scaled n k - scaled n m = ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ← ih, ← scaled_diff hsurv m]
    ring

private lemma scaled_sub_bounds {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0)
    {k m : ℕ} (hkm : k ≤ m) :
    (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) ≤ scaled n k - scaled n m ∧
    scaled n k - scaled n m ≤ (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) := by
  rw [scaled_sub_eq_sum hsurv hkm]
  have hlo : ∑ j ∈ Finset.Ico k m, (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤
      ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ j := by positivity
    have hdef : (1 / 5 : ℝ) ≤ defect ((step^[j]) n) := by unfold defect; split_ifs <;> norm_num
    nlinarith
  have hhi : ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) ≤
      ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ j := by positivity
    have hdef : defect ((step^[j]) n) ≤ 1 := by unfold defect; split_ifs <;> norm_num
    nlinarith
  rw [← Finset.mul_sum, geom_sum_Ico k m hkm] at hlo
  rw [geom_sum_Ico k m hkm] at hhi
  constructor <;> linarith

private lemma exists_mahler_limit {n : ℕ} (hn : 4 ≤ n) (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ∃ α : ℝ, 0 < α ∧
      (∀ k : ℕ, (1 / 2 : ℝ) < ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) ∧
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) := by
  have hbdd : BddBelow (Set.range (scaled n)) := by
    refine ⟨(n : ℝ) - 5 / 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hhi := (scaled_sub_bounds hsurv (Nat.zero_le m)).2
    have h0 : scaled n 0 = (n : ℝ) := by simp [scaled]
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
    linarith
  set α := ⨅ m, scaled n m
  have htend : Filter.Tendsto (scaled n) Filter.atTop (nhds α) :=
    tendsto_atTop_ciInf (scaled_antitone hsurv) hbdd
  have hpowTend : Filter.Tendsto (fun m : ℕ => (3 / 5 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hα_pos : 0 < α := by
    have hge : (n : ℝ) - 5 / 2 ≤ α := by
      refine le_ciInf fun m => ?_
      have hhi := (scaled_sub_bounds hsurv (Nat.zero_le m)).2
      have h0 : scaled n 0 = (n : ℝ) := by simp [scaled]
      have hpow : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
      linarith
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hstrict : ∀ k : ℕ, (1 / 2 : ℝ) < ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
      ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ) := by
    intro k
    have hcancel : (5 / 3 : ℝ) ^ k * (3 / 5 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hdelta : ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k = (5 / 3 : ℝ) ^ k * (scaled n k - α) := by
      unfold scaled
      calc ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k
          = 1 * ((step^[k]) n : ℝ) - (5 / 3 : ℝ) ^ k * α := by ring
        _ = ((5 / 3 : ℝ) ^ k * (3 / 5 : ℝ) ^ k) * ((step^[k]) n : ℝ) - (5 / 3 : ℝ) ^ k * α := by rw [hcancel]
        _ = (5 / 3 : ℝ) ^ k * ((3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ) - α) := by ring
    rw [hdelta]
    have h53pos : 0 < (5 / 3 : ℝ) ^ k := by positivity
    constructor
    · obtain ⟨j, hkj, hj1⟩ := exists_mod_eq_one hn hsurv k
      have hge : (1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤ scaled n k - α := by
        have hlim1 : Filter.Tendsto (fun m => (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) +
            (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j) Filter.atTop
            (nhds ((1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - 0) + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j)) := by
          exact ((tendsto_const_nhds.sub hpowTend).const_mul (1 / 2 : ℝ)).add tendsto_const_nhds
        have hlim2 : Filter.Tendsto (fun m => scaled n k - scaled n m) Filter.atTop
            (nhds (scaled n k - α)) := tendsto_const_nhds.sub htend
        have hev : ∀ᶠ m in Filter.atTop,
            (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤
              scaled n k - scaled n m := by
          rw [Filter.eventually_atTop]
          refine ⟨j + 1, fun m hm => ?_⟩
          have hkm : k ≤ m := by omega
          rw [scaled_sub_eq_sum hsurv hkm]
          have hjmem : j ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨hkj, by omega⟩
          have hsum : ∑ i ∈ Finset.Ico k m, ((1 / 5 : ℝ) * (3 / 5 : ℝ) ^ i +
              if i = j then (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j else 0) ≤
              ∑ i ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ i * defect ((step^[i]) n) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hpow : 0 ≤ (3 / 5 : ℝ) ^ i := by positivity
            by_cases hij : i = j
            · subst hij
              have hdef : defect ((step^[i]) n) = 1 := by simp [defect, hj1]
              rw [if_pos rfl, hdef]
              linarith
            · rw [if_neg hij]
              have hdef : (1 / 5 : ℝ) ≤ defect ((step^[i]) n) := by unfold defect; split_ifs <;> norm_num
              nlinarith
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, geom_sum_Ico k m hkm,
              Finset.sum_ite_eq' _ j, if_pos hjmem] at hsum
          linarith
        simpa using le_of_tendsto_of_tendsto hlim1 hlim2 hev
      have hposj : 0 < (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
      have hstrict_u : (1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k < scaled n k - α := by linarith
      calc (1 / 2 : ℝ) = (5 / 3 : ℝ) ^ k * ((1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k) := by
            rw [← mul_assoc, mul_comm ((5 / 3 : ℝ) ^ k), mul_assoc, hcancel]; ring
        _ < (5 / 3 : ℝ) ^ k * (scaled n k - α) := mul_lt_mul_of_pos_left hstrict_u h53pos
    · obtain ⟨j, hkj, hj2⟩ := exists_mod_eq_two hn hsurv k
      have hle : scaled n k - α ≤ (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by
        have hlim1 : Filter.Tendsto (fun m => scaled n k - scaled n m) Filter.atTop
            (nhds (scaled n k - α)) := tendsto_const_nhds.sub htend
        have hlim2 : Filter.Tendsto (fun m => (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) -
            (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j) Filter.atTop
            (nhds ((5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - 0) - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j)) := by
          exact ((tendsto_const_nhds.sub hpowTend).const_mul (5 / 2 : ℝ)).sub tendsto_const_nhds
        have hev : ∀ᶠ m in Filter.atTop,
            scaled n k - scaled n m ≤
              (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by
          rw [Filter.eventually_atTop]
          refine ⟨j + 1, fun m hm => ?_⟩
          have hkm : k ≤ m := by omega
          rw [scaled_sub_eq_sum hsurv hkm]
          have hjmem : j ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨hkj, by omega⟩
          have hsum : ∑ i ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ i * defect ((step^[i]) n) ≤
              ∑ i ∈ Finset.Ico k m, ((3 / 5 : ℝ) ^ i -
                if i = j then (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hpow : 0 ≤ (3 / 5 : ℝ) ^ i := by positivity
            by_cases hij : i = j
            · subst hij
              have hdef : defect ((step^[i]) n) = 1 / 5 := by
                unfold defect
                have : (step^[i]) n % 3 ≠ 1 := by omega
                simp [this]
              rw [if_pos rfl, hdef]
              linarith
            · rw [if_neg hij]
              have hdef : defect ((step^[i]) n) ≤ 1 := by unfold defect; split_ifs <;> norm_num
              nlinarith
          rw [Finset.sum_sub_distrib, geom_sum_Ico k m hkm,
              Finset.sum_ite_eq' _ j, if_pos hjmem] at hsum
          linarith
        simpa using le_of_tendsto_of_tendsto hlim1 hlim2 hev
      have hposj : 0 < (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
      have hstrict_u : scaled n k - α < (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k := by linarith
      calc (5 / 3 : ℝ) ^ k * (scaled n k - α)
          < (5 / 3 : ℝ) ^ k * ((5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k) := mul_lt_mul_of_pos_left hstrict_u h53pos
        _ = (5 / 2 : ℝ) := by
            rw [← mul_assoc, mul_comm ((5 / 3 : ℝ) ^ k), mul_assoc, hcancel]; ring
  refine ⟨α, hα_pos, hstrict, fun k => ?_⟩
  set xk := (step^[k]) n
  set δk := (xk : ℝ) - α * (5 / 3 : ℝ) ^ k
  set δnext := ((step^[k + 1]) n : ℝ) - α * (5 / 3 : ℝ) ^ (k + 1)
  have hnext := hstrict (k + 1)
  have hrel : δk = defect xk + (3 / 5 : ℝ) * δnext := by
    have hstep := step_real_eq (hsurv k)
    have hxk1 : (step^[k + 1]) n = step xk := Function.iterate_succ_apply' step k n
    simp only [δk, δnext, hxk1, pow_succ]
    linarith
  by_cases h1 : xk % 3 = 1
  · have hdef : defect xk = 1 := by simp [defect, h1]
    have hδ_lo : (13 / 10 : ℝ) < δk := by linarith [hrel, hdef, hnext.1]
    have hδ_hi : δk < (5 / 2 : ℝ) := (hstrict k).2
    have hxk_eq : (xk : ℝ) = 3 * ((xk / 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : xk = 3 * (xk / 3) + 1)
    let z : ℤ := ((xk / 3 : ℕ) : ℤ) - 1
    have hz : (z : ℝ) = ((xk / 3 : ℕ) : ℝ) - 1 := by
      simp only [z, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    have hval : (α / 3) * (5 / 3 : ℝ) ^ k = (z : ℝ) + (4 / 3 - δk / 3) := by
      linarith [show δk = (xk : ℝ) - α * (5 / 3 : ℝ) ^ k from rfl, hxk_eq, hz]
    have hfr : Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) = 4 / 3 - δk / 3 := by
      rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hdef : defect xk = 1 / 5 := by simp [defect, h1]
    have hδ_lo : (1 / 2 : ℝ) < δk := (hstrict k).1
    have hδ_hi : δk < (17 / 10 : ℝ) := by linarith [hrel, hdef, hnext.2]
    have hxk_eq : (xk : ℝ) = 3 * ((xk / 3 : ℕ) : ℝ) + 2 := by
      have := hsurv k
      exact_mod_cast (by omega : xk = 3 * (xk / 3) + 2)
    let z : ℤ := ((xk / 3 : ℕ) : ℤ)
    have hz : (z : ℝ) = ((xk / 3 : ℕ) : ℝ) := by simp only [z, Int.cast_natCast]
    have hval : (α / 3) * (5 / 3 : ℝ) ^ k = (z : ℝ) + (2 / 3 - δk / 3) := by
      linarith [show δk = (xk : ℝ) - α * (5 / 3 : ℝ) ^ k from rfl, hxk_eq, hz]
    have hfr : Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) = 2 / 3 - δk / 3 := by
      rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma stops_of_mod9_eq_2 {n : ℕ} (h : n % 9 = 2) :
    ∃ j : ℕ, (step^[j]) n % 3 = 0 := by
  refine ⟨1, ?_⟩
  change step n % 3 = 0
  unfold step
  rw [if_neg (by omega)]
  omega

private lemma stops_of_mod27_eq_17 {n : ℕ} (h : n % 27 = 17) :
    ∃ j : ℕ, (step^[j]) n % 3 = 0 := by
  refine ⟨2, ?_⟩
  change step (step n) % 3 = 0
  have h1 : step n = 5 * (n / 3) + 3 := by unfold step; rw [if_neg (by omega)]
  rw [h1]
  unfold step
  rw [if_pos (by omega)]
  omega

private lemma stops_of_mod27_eq_23 {n : ℕ} (h : n % 27 = 23) :
    ∃ j : ℕ, (step^[j]) n % 3 = 0 := by
  refine ⟨2, ?_⟩
  change step (step n) % 3 = 0
  have h1 : step n = 5 * (n / 3) + 3 := by unfold step; rw [if_neg (by omega)]
  rw [h1]
  unfold step
  rw [if_neg (by omega)]
  omega

end A064537MahlerH2

namespace OMA.R_oeis_a064537_R1_H2_R1_H2_R1
open A064537MahlerH2

/-- Surviving large primitive seeds with `n % 27 ∈ {5, 14}` (initial `2 → 2` run)
and an aperiodic `(5/3)^k` Mahler scaling limit still reach a multiple of 3. -/
def H1 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  ∀ n : ℕ, 100000000 < n → (n % 27 = 5 ∨ n % 27 = 14) → n % 5 ≠ 0 → n % 5 ≠ 3 →
    ∀ α : ℝ, 0 < α →
      (¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (f^[k + p]) n % 3 = (f^[k]) n % 3) →
      (∀ k : ℕ, (1 / 2 : ℝ) < ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) →
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) →
      ∃ j : ℕ, (f^[j]) n % 3 = 0

/-- Surviving large primitive seeds with `n % 27 ∈ {8, 26}` (initial `2 → 1` transition)
and an aperiodic `(5/3)^k` Mahler scaling limit still reach a multiple of 3. -/
def H2 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  ∀ n : ℕ, 100000000 < n → (n % 27 = 8 ∨ n % 27 = 26) → n % 5 ≠ 0 → n % 5 ≠ 3 →
    ∀ α : ℝ, 0 < α →
      (¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (f^[k + p]) n % 3 = (f^[k]) n % 3) →
      (∀ k : ℕ, (1 / 2 : ℝ) < ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) →
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) →
      ∃ j : ℕ, (f^[j]) n % 3 = 0

theorem main : H1 → H2 → OMA.R_oeis_a064537_R1_H2_R1.H2 := by
  intro h1 h2 n hbig hm3 hm50 hm53
  by_cases h9 : n % 9 = 2
  · exact stops_of_mod9_eq_2 h9
  by_cases h27_17 : n % 27 = 17
  · exact stops_of_mod27_eq_17 h27_17
  by_cases h27_23 : n % 27 = 23
  · exact stops_of_mod27_eq_23 h27_23
  by_contra hno
  push Not at hno
  have hn4 : 4 ≤ n := by omega
  have haper := not_eventually_periodic hn4 hno
  obtain ⟨α, hα, hbounds, hfract⟩ := exists_mahler_limit hn4 hno
  have hcases : (n % 27 = 5 ∨ n % 27 = 14) ∨ (n % 27 = 8 ∨ n % 27 = 26) := by omega
  rcases hcases with hA | hB
  · obtain ⟨j, hj⟩ := h1 n hbig hA hm50 hm53 α hα haper hbounds hfract
    exact hno j hj
  · obtain ⟨j, hj⟩ := h2 n hbig hB hm50 hm53 α hα haper hbounds hfract
    exact hno j hj

end OMA.R_oeis_a064537_R1_H2_R1_H2_R1
