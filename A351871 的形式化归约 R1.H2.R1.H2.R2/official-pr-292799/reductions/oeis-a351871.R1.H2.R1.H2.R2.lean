import OMAReductions.R_oeis_a351871_R1_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Wronskian elimination and prime-smoothness reduction for arithmetic rays

Any drifting finite arithmetic-ray certificate `(P, b, v)` for the mixed branch
of Gerbicz's conjecture (OEIS A351871) with `v 0 ≠ 0` can be reduced to a
purely periodic Wronskian system `(P, C, g, w, e)` that completely eliminates
the base sequence `b` and the finite gcd-probe condition:

1. Positivity and constant content: `v` is strictly positive, its adjacent gcd
   `C = gcd(v_i, v_{i+1})` is constant across the period, and the primitive
   drift `w_i = v_i / C` is coprime on adjacent indices and satisfies
   `g_i * w_{i+2} = w_i + w_{i+1}`.
2. Divisibility and parity: every divisor letter `g_i` divides `C`, at least
   one `g_i` is even (so `2 ∣ C`), at least one `g_i` equals `1`, the period
   satisfies `3 ≤ P`, and `2^P < ∏_{i < P} g_i` (ruling out the constant
   `g_i = 2` case via a 3-adic obstruction on the Wronskian).
3. Wronskian elimination: the scaled Wronskian
   `e_i = (b_i * w_{i+1} - b_{i+1} * w_i) / g_i` is a nonzero periodic integer
   sequence satisfying `g_{i+1} * e_{i+1} + e_i = -g_i * w_{i+1}` and the exact
   telescoping identity `C = -∑_{i < P} (g_i * e_i) / (w_i * w_{i+1})`.
4. Prime smoothness: the constant-gcd condition along the arithmetic ray forces
   every prime `p ∣ e_i` to divide `C / g_i`.

This splits `OMA.R_oeis_a351871_R1_H2_R1.H2` into two disjoint regimes for the
eliminated Wronskian system:
- `H1`: no eliminated periodic Wronskian system has uniformly negative `e`
  (`∀ i < P, e i < 0`).
- `H2`: no eliminated periodic Wronskian system has a positive entry `e i > 0`.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2

open OMA.R_oeis_a351871_R1_H2_R1

/-- No eliminated periodic Wronskian system has uniformly negative `e`. -/
def H1 : Prop :=
  ∀ (P C : ℕ) (g w : ℕ → ℕ) (e : ℕ → ℤ),
    3 ≤ P → 0 < C → 2 ∣ C →
    (∀ i ≤ P + 1, 0 < w i) → (∀ i ≤ P, 0 < g i) → (∀ i ≤ P, e i ≠ 0) →
    g P = g 0 → w P = w 0 → w (P + 1) = w 1 → e P = e 0 →
    2 ^ P < ∏ i ∈ Finset.range P, g i →
    (∃ i < P, g i = 1) → (∃ i < P, 2 ∣ g i) →
    (∀ i < P, (w i).gcd (w (i + 1)) = 1 ∧ g i * w (i + 2) = w i + w (i + 1)) →
    (∀ i < P, (g (i + 1) : ℤ) * e (i + 1) + e i = -(g i : ℤ) * (w (i + 1) : ℤ)) →
    (∀ i < P, g i ∣ C) →
    (∀ i < P, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ e i → p ∣ (C / g i)) →
    (C : ℚ) = -∑ i ∈ Finset.range P, ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) →
    ¬ (∀ i < P, e i < 0)

/-- No eliminated periodic Wronskian system has a positive entry `e i > 0`. -/
def H2 : Prop :=
  ∀ (P C : ℕ) (g w : ℕ → ℕ) (e : ℕ → ℤ),
    3 ≤ P → 0 < C → 2 ∣ C →
    (∀ i ≤ P + 1, 0 < w i) → (∀ i ≤ P, 0 < g i) → (∀ i ≤ P, e i ≠ 0) →
    g P = g 0 → w P = w 0 → w (P + 1) = w 1 → e P = e 0 →
    2 ^ P < ∏ i ∈ Finset.range P, g i →
    (∃ i < P, g i = 1) → (∃ i < P, 2 ∣ g i) →
    (∀ i < P, (w i).gcd (w (i + 1)) = 1 ∧ g i * w (i + 2) = w i + w (i + 1)) →
    (∀ i < P, (g (i + 1) : ℤ) * e (i + 1) + e i = -(g i : ℤ) * (w (i + 1) : ℤ)) →
    (∀ i < P, g i ∣ C) →
    (∀ i < P, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ e i → p ∣ (C / g i)) →
    (C : ℚ) = -∑ i ∈ Finset.range P, ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) →
    ¬ (∃ i < P, 0 < e i)

theorem prod_shift_one {α : Type*} [CommMonoid α] (f : ℕ → α) (P : ℕ) (hP : 0 < P)
    (hper : f P = f 0) :
    ∏ i ∈ Finset.range P, f (i + 1) = ∏ i ∈ Finset.range P, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  rw [Finset.prod_range_succ, Finset.prod_range_succ', hper, mul_comm]

private theorem prod_shift_two {α : Type*} [CommMonoid α] (f : ℕ → α) (P : ℕ) (hP : 0 < P)
    (h0 : f P = f 0) (h1 : f (P + 1) = f 1) :
    ∏ i ∈ Finset.range P, f (i + 2) = ∏ i ∈ Finset.range P, f i := by
  calc
    ∏ i ∈ Finset.range P, f (i + 2)
      = ∏ i ∈ Finset.range P, f ((i + 1) + 1) := rfl
    _ = ∏ i ∈ Finset.range P, f (i + 1) :=
        prod_shift_one (fun i => f (i + 1)) P hP h1
    _ = ∏ i ∈ Finset.range P, f i :=
        prod_shift_one f P hP h0

private theorem amgm_nat (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private theorem amgm_nat_eq {x y : ℕ} (h : 4 * (x * y) = (x + y) ^ 2) : x = y := by
  have hZ : (4 : ℤ) * ((x : ℤ) * (y : ℤ)) = ((x : ℤ) + (y : ℤ)) ^ 2 := by exact_mod_cast h
  have hsq : ((x : ℤ) - (y : ℤ)) ^ 2 = 0 := by linarith
  have hsub : (x : ℤ) - (y : ℤ) = 0 := sq_eq_zero_iff.mp hsq
  omega

private theorem prod_eq_of_le {P : ℕ} {f h : ℕ → ℕ}
    (hle : ∀ i < P, f i ≤ h i) (hpos : ∀ i < P, 0 < f i)
    (heq : ∏ i ∈ Finset.range P, f i = ∏ i ∈ Finset.range P, h i) :
    ∀ i < P, f i = h i := by
  intro i hi
  by_contra hne
  have hlt : f i < h i := Nat.lt_of_le_of_ne (hle i hi) hne
  have hstrict : ∏ j ∈ Finset.range P, f j < ∏ j ∈ Finset.range P, h j := by
    refine Finset.prod_lt_prod (fun j hj => hpos j (Finset.mem_range.mp hj))
      (fun j hj => hle j (Finset.mem_range.mp hj)) ⟨i, Finset.mem_range.mpr hi, hlt⟩
  omega

private theorem exists_mod_zero_of_coprime {a u p : ℕ} (hp : p.Prime) (hcop : ¬ p ∣ u) :
    ∃ k : ℕ, p ∣ a + k * u := by
  have hc : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hcop).symm
  have hbez : (1 : ℤ) = (u : ℤ) * Int.gcdA (u : ℤ) (p : ℤ) + (p : ℤ) * Int.gcdB (u : ℤ) (p : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (u : ℤ) (p : ℤ)
    have hg : Int.gcd (u : ℤ) (p : ℤ) = 1 := by exact_mod_cast hc
    simpa [hg] using h
  let m : ℕ := (Int.gcdA (u : ℤ) (p : ℤ) % (p : ℤ)).toNat
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hm_nonneg : 0 ≤ Int.gcdA (u : ℤ) (p : ℤ) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hm_cast : (m : ℤ) = Int.gcdA (u : ℤ) (p : ℤ) % (p : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have hum : (p : ℤ) ∣ (u : ℤ) * (m : ℤ) - 1 := by
    have hmod : (p : ℤ) ∣ Int.gcdA (u : ℤ) (p : ℤ) - (m : ℤ) := by
      rw [hm_cast]
      exact ⟨Int.gcdA (u : ℤ) (p : ℤ) / (p : ℤ), by
        have := Int.mul_ediv_add_emod (Int.gcdA (u : ℤ) (p : ℤ)) (p : ℤ)
        linarith⟩
    obtain ⟨q, hq⟩ := hmod
    refine ⟨-Int.gcdB (u : ℤ) (p : ℤ) - (u : ℤ) * q, ?_⟩
    linear_combination -hbez - (u : ℤ) * hq
  let r : ℕ := p - a % p
  refine ⟨m * r, ?_⟩
  apply Int.ofNat_dvd.mp
  have h1 : (p : ℤ) ∣ (a : ℤ) + (r : ℤ) := by
    have hlt : a % p < p := Nat.mod_lt a hp.pos
    have hr : (r : ℤ) = (p : ℤ) - ((a % p : ℕ) : ℤ) := by
      dsimp [r]
      omega
    rw [hr]
    refine ⟨(a / p : ℕ) + 1, ?_⟩
    have hdiv : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have hdivZ : (a : ℤ) = (p : ℤ) * (a / p : ℕ) + (a % p : ℕ) := by exact_mod_cast hdiv
    linarith
  have h2 : ((a + m * r * u : ℕ) : ℤ) = ((a : ℤ) + (r : ℤ)) + (r : ℤ) * ((u : ℤ) * (m : ℤ) - 1) := by
    push_cast
    ring
  rw [h2]
  exact dvd_add h1 (dvd_mul_of_dvd_right hum (r : ℤ))

private theorem coprime_cancel_mul_zero {a b u v : ℕ} (ha : 0 < a)
    (hcol : (a : ℤ) * (v : ℤ) = (b : ℤ) * (u : ℤ))
    (h1 : (a + u).gcd (b + v) = a.gcd b) : u = 0 := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let a' := a / g
  let b' := b / g
  have ha' : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha'_pos : 0 < a' := by
    by_contra h0
    have h0' : a' = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at ha'
    omega
  have hcop : a'.gcd b' = 1 := by
    have hmul : g * a'.gcd b' = g := by
      rw [← Nat.gcd_mul_left, ha', hb']
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa using hmul)
  have hcolN : a * v = b * u := by exact_mod_cast hcol
  have hcol' : a' * v = b' * u := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (a' * v) = (g * a') * v := by ring
      _ = a * v := by rw [ha']
      _ = b * u := hcolN
      _ = (g * b') * u := by rw [hb']
      _ = g * (b' * u) := by ring
  have hdvd : a' ∣ u := by
    have hcop' : Nat.Coprime a' b' := hcop
    exact hcop'.dvd_of_dvd_mul_left ⟨v, hcol'.symm⟩
  obtain ⟨q, hq⟩ := hdvd
  have hv : v = b' * q := by
    apply Nat.eq_of_mul_eq_mul_left ha'_pos
    calc
      a' * v = b' * u := hcol'
      _ = b' * (a' * q) := by rw [hq]
      _ = a' * (b' * q) := by ring
  have hg_eq : (g + q) * a'.gcd b' = g := by
    rw [← Nat.gcd_mul_left]
    have hL : (g + q) * a' = a + u := by rw [← ha', hq]; ring
    have hR : (g + q) * b' = b + v := by rw [← hb', hv]; ring
    rw [hL, hR]
    exact h1
  rw [hcop, mul_one] at hg_eq
  have hq0 : q = 0 := by omega
  rw [hq, hq0, mul_zero]

private theorem no_constant_two_wronskian {P : ℕ} (hP : 0 < P) {e : ℕ → ℤ}
    (heP : e P = e 0) (hrec : ∀ i < P, 2 * e (i + 1) + e i = -2) : False := by
  have hstep : ∀ i < P, 2 * (3 * e (i + 1) + 2).natAbs = (3 * e i + 2).natAbs := by
    intro i hi
    have h1 : (2 : ℤ) * (3 * e (i + 1) + 2) = -(3 * e i + 2) := by
      linarith [hrec i hi]
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_neg] at h2
    exact h2
  have hprod : ∏ i ∈ Finset.range P, (2 * (3 * e (i + 1) + 2).natAbs) =
      ∏ i ∈ Finset.range P, (3 * e i + 2).natAbs :=
    Finset.prod_congr rfl fun i hi => hstep i (Finset.mem_range.mp hi)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hshift : ∏ i ∈ Finset.range P, (3 * e (i + 1) + 2).natAbs =
      ∏ i ∈ Finset.range P, (3 * e i + 2).natAbs :=
    prod_shift_one (fun i => (3 * e i + 2).natAbs) P hP (by rw [heP])
  rw [hshift] at hprod
  have h2P : 2 ≤ 2 ^ P := by
    have : 1 ≤ P := hP
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) this
  have hQ0 : ∏ i ∈ Finset.range P, (3 * e i + 2).natAbs = 0 := by
    by_contra hne
    have hpos : 0 < ∏ i ∈ Finset.range P, (3 * e i + 2).natAbs := Nat.pos_of_ne_zero hne
    nlinarith
  obtain ⟨i, _, hz⟩ := Finset.prod_eq_zero_iff.mp hQ0
  have hzero : 3 * e i + 2 = 0 := Int.natAbs_eq_zero.mp hz
  omega

private theorem exists_unit_letter {P : ℕ} {g w : ℕ → ℕ} (hP : 3 ≤ P)
    (hw_pos : ∀ i ≤ P + 1, 0 < w i) (hg_pos : ∀ i ≤ P, 0 < g i)
    (hwP : w P = w 0) (hwP1 : w (P + 1) = w 1)
    (h2P_lt : 2 ^ P < ∏ i ∈ Finset.range P, g i)
    (hw_cop : ∀ i < P, (w i).gcd (w (i + 1)) = 1)
    (hw_rec : ∀ i < P, g i * w (i + 2) = w i + w (i + 1)) :
    ∃ i < P, g i = 1 := by
  have hP0 : 0 < P := by omega
  have hne : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP0⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range P) w hne
  have hm : m < P := Finset.mem_range.mp hm_mem
  let i : ℕ := if 2 ≤ m then m - 2 else m + P - 2
  have hi : i < P := by dsimp [i]; split_ifs <;> omega
  have hwi2 : w (i + 2) = w m := by
    dsimp [i]
    split_ifs with h2m
    · rw [show m - 2 + 2 = m by omega]
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · rw [show 0 + P - 2 + 2 = P by omega, hwP]
      · rw [show 1 + P - 2 + 2 = P + 1 by omega, hwP1]
  have hle_i : w i ≤ w m := hm_max i (Finset.mem_range.mpr hi)
  have hle_i1 : w (i + 1) ≤ w m := by
    by_cases hlt : i + 1 < P
    · exact hm_max (i + 1) (Finset.mem_range.mpr hlt)
    · have hEq : i + 1 = P := by omega
      rw [hEq, hwP]
      exact hm_max 0 (Finset.mem_range.mpr hP0)
  have hrec := hw_rec i hi
  rw [hwi2] at hrec
  have hwm_pos : 0 < w m := hw_pos m (by omega)
  have hgi_le : g i ≤ 2 := by
    have hmul : g i * w m ≤ 2 * w m := by omega
    exact Nat.le_of_mul_le_mul_right hmul hwm_pos
  have hgi_pos : 0 < g i := hg_pos i (by omega)
  by_cases hgi1 : g i = 1
  · exact ⟨i, hi, hgi1⟩
  · have hgi2 : g i = 2 := by omega
    rw [hgi2] at hrec
    have hwi_eq : w i = w m := by omega
    have hwi1_eq : w (i + 1) = w m := by omega
    have hwm1 : w m = 1 := by
      have h := hw_cop i hi
      rw [hwi_eq, hwi1_eq, Nat.gcd_self] at h
      exact h
    have hw_all1 : ∀ j ≤ P + 1, w j = 1 := by
      intro j hj
      by_cases hlt : j < P
      · have hj1 := hw_pos j hj
        have hj2 := hm_max j (Finset.mem_range.mpr hlt)
        omega
      · by_cases hjP : j = P
        · rw [hjP, hwP]
          have hj1 := hw_pos 0 (by omega)
          have hj2 := hm_max 0 (Finset.mem_range.mpr hP0)
          omega
        · have hjP1 : j = P + 1 := by omega
          rw [hjP1, hwP1]
          have hj1 := hw_pos 1 (by omega)
          have hj2 := hm_max 1 (Finset.mem_range.mpr (by omega))
          omega
    have hg_all2 : ∀ j < P, g j = 2 := by
      intro j hj
      have h := hw_rec j hj
      rw [hw_all1 j (by omega), hw_all1 (j + 1) (by omega), hw_all1 (j + 2) (by omega)] at h
      omega
    have hprod2 : ∏ j ∈ Finset.range P, g j = 2 ^ P := by
      rw [Finset.prod_congr rfl fun j hj => hg_all2 j (Finset.mem_range.mp hj),
        Finset.prod_const, Finset.card_range]
    omega

private theorem telescope_content {P C : ℕ} {b g w : ℕ → ℕ} {e : ℕ → ℤ}
    (hbP : b P = b 0 + C * w 0) (hwP : w P = w 0)
    (hw_pos : ∀ i ≤ P + 1, 0 < w i)
    (hge : ∀ i < P, (g i : ℤ) * e i = (b i : ℤ) * (w (i + 1) : ℤ) - (b (i + 1) : ℤ) * (w i : ℤ)) :
    (C : ℚ) = -∑ i ∈ Finset.range P, ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) := by
  have hterm : ∀ i < P,
      ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) =
        (b i : ℚ) / (w i : ℚ) - (b (i + 1) : ℚ) / (w (i + 1) : ℚ) := by
    intro i hi
    have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hw_pos i (by omega)).ne'
    have hwi1 : (w (i + 1) : ℚ) ≠ 0 := by exact_mod_cast (hw_pos (i + 1) (by omega)).ne'
    have hgeQ : (g i : ℚ) * (e i : ℚ) =
        (b i : ℚ) * (w (i + 1) : ℚ) - (b (i + 1) : ℚ) * (w i : ℚ) := by
      exact_mod_cast hge i hi
    field_simp [hwi, hwi1]
    linarith
  have hsum : ∑ i ∈ Finset.range P, ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) =
      (b 0 : ℚ) / (w 0 : ℚ) - (b P : ℚ) / (w P : ℚ) := by
    rw [Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_range.mp hi)]
    exact Finset.sum_range_sub' (fun i => (b i : ℚ) / (w i : ℚ)) P
  rw [hsum, hbP, hwP]
  have hw0Q : (w 0 : ℚ) ≠ 0 := by exact_mod_cast (hw_pos 0 (by omega)).ne'
  push_cast
  field_simp [hw0Q]
  ring

private theorem prime_smooth_step {b0 b1 v0 v1 g C w0 w1 : ℕ} {e0 : ℤ}
    (hg_pos : 0 < g) (hg_eq : b0.gcd b1 = g) (hg_dvd_C : g ∣ C)
    (hCw0 : C * w0 = v0) (hCw1 : C * w1 = v1) (hw_cop : w0.gcd w1 = 1)
    (hge : (g : ℤ) * e0 = (b0 : ℤ) * (w1 : ℤ) - (b1 : ℤ) * (w0 : ℤ))
    (hall_k : ∀ k : ℕ, (b0 + k * v0).gcd (b1 + k * v1) = g)
    {p : ℕ} (hp : p.Prime) (hpe : (p : ℤ) ∣ e0) : p ∣ (C / g) := by
  by_contra hnot_q
  let q : ℕ := C / g
  have hq : g * q = C := Nat.mul_div_cancel' hg_dvd_C
  let a' : ℕ := b0 / g
  let b' : ℕ := b1 / g
  have ha' : g * a' = b0 := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_left b0 b1)
  have hb' : g * b' = b1 := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right b0 b1)
  have hg_neZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have he_eq : (a' : ℤ) * (w1 : ℤ) - (b' : ℤ) * (w0 : ℤ) = e0 := by
    apply mul_left_cancel₀ hg_neZ
    rw [hge]
    have ha'Z : (g : ℤ) * (a' : ℤ) = (b0 : ℤ) := by exact_mod_cast ha'
    have hb'Z : (g : ℤ) * (b' : ℤ) = (b1 : ℤ) := by exact_mod_cast hb'
    linear_combination (w1 : ℤ) * ha'Z - (w0 : ℤ) * hb'Z
  have hcop_k : ∀ k : ℕ, (a' + k * (q * w0)).gcd (b' + k * (q * w1)) = 1 := by
    intro k
    have hk := hall_k k
    have hL : g * (a' + k * (q * w0)) = b0 + k * v0 := by
      rw [← hCw0, ← hq, ← ha']; ring
    have hR : g * (b' + k * (q * w1)) = b1 + k * v1 := by
      rw [← hCw1, ← hq, ← hb']; ring
    have hmul : g * (a' + k * (q * w0)).gcd (b' + k * (q * w1)) = g := by
      rw [← Nat.gcd_mul_left, hL, hR]; exact hk
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hnot_both : ¬ (p ∣ w0 ∧ p ∣ w1) := by
    rintro ⟨hd1, hd2⟩
    have hd := Nat.dvd_gcd hd1 hd2
    rw [hw_cop] at hd
    exact hp.not_dvd_one hd
  by_cases hpw0 : p ∣ w0
  · have hnot_w1 : ¬ p ∣ w1 := fun h => hnot_both ⟨hpw0, h⟩
    have hnot_u : ¬ p ∣ q * w1 := fun h => (hp.dvd_mul.mp h).elim hnot_q hnot_w1
    obtain ⟨k, hk⟩ := exists_mod_zero_of_coprime (a := b') hp hnot_u
    have hkZ : (p : ℤ) ∣ ((b' + k * (q * w1) : ℕ) : ℤ) := Int.ofNat_dvd.mpr hk
    have hid : (w1 : ℤ) * ((a' + k * (q * w0) : ℕ) : ℤ) =
        (w0 : ℤ) * ((b' + k * (q * w1) : ℕ) : ℤ) + e0 := by
      push_cast
      linear_combination he_eq
    have hdvdZ : (p : ℤ) ∣ (w1 : ℤ) * ((a' + k * (q * w0) : ℕ) : ℤ) := by
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hkZ _) hpe
    have hdvdN : p ∣ w1 * (a' + k * (q * w0)) := by exact_mod_cast hdvdZ
    have hdvdA : p ∣ a' + k * (q * w0) := (hp.dvd_mul.mp hdvdN).resolve_left hnot_w1
    have hgcd1 := Nat.dvd_gcd hdvdA hk
    rw [hcop_k k] at hgcd1
    exact hp.not_dvd_one hgcd1
  · have hnot_u : ¬ p ∣ q * w0 := fun h => (hp.dvd_mul.mp h).elim hnot_q hpw0
    obtain ⟨k, hk⟩ := exists_mod_zero_of_coprime (a := a') hp hnot_u
    have hkZ : (p : ℤ) ∣ ((a' + k * (q * w0) : ℕ) : ℤ) := Int.ofNat_dvd.mpr hk
    have hid : (w0 : ℤ) * ((b' + k * (q * w1) : ℕ) : ℤ) =
        (w1 : ℤ) * ((a' + k * (q * w0) : ℕ) : ℤ) - e0 := by
      push_cast
      linear_combination -he_eq
    have hdvdZ : (p : ℤ) ∣ (w0 : ℤ) * ((b' + k * (q * w1) : ℕ) : ℤ) := by
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hkZ _) hpe
    have hdvdN : p ∣ w0 * (b' + k * (q * w1)) := by exact_mod_cast hdvdZ
    have hdvdB : p ∣ b' + k * (q * w1) := (hp.dvd_mul.mp hdvdN).resolve_left hpw0
    have hgcd1 := Nat.dvd_gcd hk hdvdB
    rw [hcop_k k] at hgcd1
    exact hp.not_dvd_one hgcd1

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1.H2 := by
  intro h1 h2 P b v hP hb_pos hmix hbP hbP1 hvP hvP1 hrules
  by_contra hv0
  let g : ℕ → ℕ := fun i => (b i).gcd (b (i + 1))
  have hg_pos : ∀ i ≤ P, 0 < g i := fun i hi =>
    Nat.gcd_pos_of_pos_left _ (hb_pos i (by omega))
  have hall_k : ∀ i < P, ∀ k : ℕ, (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g i := by
    intro i hi k
    exact finite_gcd_probe (b i) (b (i + 1)) (v i) (v (i + 1))
      (hb_pos i (by omega)) (hrules i hi).2.2 k
  have hgP : g P = g 0 := by
    change (b P).gcd (b (P + 1)) = g 0
    rw [hbP, hbP1]
    simpa using hall_k 0 hP 1
  -- Strict positivity of v
  have hv_pos_ge2 : ∀ i ≤ P + 1, 2 ≤ i → 0 < v i := by
    intro i hi h2i
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h2' : i = 1
      · subst h2'
        have hrec : g 0 * v 2 = v 0 + v 1 := (hrules 0 hP).2.1
        have hpos0 : 0 < v 0 := Nat.pos_of_ne_zero hv0
        have : 0 < g 0 * v 2 := by omega
        exact Nat.pos_of_mul_pos_left this
      · have hi2 : 2 ≤ i := by omega
        have hvi : 0 < v i := ih (by omega) hi2
        have hrec : g (i - 1) * v (i - 1 + 2) = v (i - 1) + v (i - 1 + 1) :=
          (hrules (i - 1) (by omega)).2.1
        have hidx1 : i - 1 + 2 = i + 1 := by omega
        have hidx2 : i - 1 + 1 = i := by omega
        rw [hidx1, hidx2] at hrec
        have : 0 < g (i - 1) * v (i + 1) := by omega
        exact Nat.pos_of_mul_pos_left this
  have hv_pos : ∀ i ≤ P + 1, 0 < v i := by
    intro i hi
    rcases i with _ | _ | i
    · exact Nat.pos_of_ne_zero hv0
    · rw [← hvP1]
      exact hv_pos_ge2 (P + 1) le_rfl (by omega)
    · exact hv_pos_ge2 (i + 2) hi (by omega)
  -- Constant content C = gcd(v i, v (i + 1))
  let C : ℕ := (v 0).gcd (v 1)
  have hC_pos : 0 < C := Nat.gcd_pos_of_pos_left _ (hv_pos 0 (by omega))
  have hcontent_step : ∀ i < P, (v (i + 1)).gcd (v (i + 2)) ∣ (v i).gcd (v (i + 1)) := by
    intro i hi
    have hrec : g i * v (i + 2) = v i + v (i + 1) := (hrules i hi).2.1
    have h1' : (v (i + 1)).gcd (v (i + 2)) ∣ v (i + 1) := Nat.gcd_dvd_left ..
    have h2' : (v (i + 1)).gcd (v (i + 2)) ∣ v (i + 2) := Nat.gcd_dvd_right ..
    have h3' : (v (i + 1)).gcd (v (i + 2)) ∣ v i + v (i + 1) := by
      rw [← hrec]
      exact dvd_mul_of_dvd_right h2' (g i)
    have h0' : (v (i + 1)).gcd (v (i + 2)) ∣ v i := (Nat.dvd_add_left h1').mp h3'
    exact Nat.dvd_gcd h0' h1'
  have hcontent_le : ∀ i ≤ P, (v i).gcd (v (i + 1)) ≤ C := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hdvd := hcontent_step i (by omega)
      have hpos : 0 < (v i).gcd (v (i + 1)) := Nat.gcd_pos_of_pos_left _ (hv_pos i (by omega))
      exact le_trans (Nat.le_of_dvd hpos hdvd) (ih (by omega))
  have hcontent_ge : ∀ i ≤ P, C ≤ (v i).gcd (v (i + 1)) := by
    intro i hi
    have hdesc : ∀ k, i + k ≤ P → (v (i + k)).gcd (v (i + k + 1)) ≤ (v i).gcd (v (i + 1)) := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hdvd := hcontent_step (i + k) (by omega)
        have hpos : 0 < (v (i + k)).gcd (v (i + k + 1)) :=
          Nat.gcd_pos_of_pos_left _ (hv_pos (i + k) (by omega))
        have hstep : (v (i + (k + 1))).gcd (v (i + (k + 1) + 1)) ≤ (v (i + k)).gcd (v (i + k + 1)) := by
          simpa [Nat.add_assoc] using Nat.le_of_dvd hpos hdvd
        exact le_trans hstep (ih (by omega))
    have hP_eq : (v P).gcd (v (P + 1)) = C := by rw [hvP, hvP1]
    have h := hdesc (P - i) (by omega)
    rw [show i + (P - i) = P by omega, hP_eq] at h
    exact h
  have hcontent : ∀ i ≤ P, (v i).gcd (v (i + 1)) = C := fun i hi =>
    le_antisymm (hcontent_le i hi) (hcontent_ge i hi)
  have hC_dvd_v : ∀ i ≤ P + 1, C ∣ v i := by
    intro i hi
    by_cases hle : i ≤ P
    · rw [← hcontent i hle]
      exact Nat.gcd_dvd_left ..
    · have hiP : i = P + 1 := by omega
      subst hiP
      rw [← hcontent P le_rfl]
      exact Nat.gcd_dvd_right ..
  -- Primitive drift w i = v i / C
  let w : ℕ → ℕ := fun i => v i / C
  have hCw : ∀ i ≤ P + 1, C * w i = v i := fun i hi =>
    Nat.mul_div_cancel' (hC_dvd_v i hi)
  have hw_pos : ∀ i ≤ P + 1, 0 < w i := by
    intro i hi
    by_contra h0
    have hw0 : w i = 0 := by omega
    have hv' := hCw i hi
    rw [hw0, mul_zero] at hv'
    have := hv_pos i hi
    omega
  have hwP : w P = w 0 := by dsimp [w]; rw [hvP]
  have hwP1 : w (P + 1) = w 1 := by dsimp [w]; rw [hvP1]
  have hw_cop : ∀ i < P, (w i).gcd (w (i + 1)) = 1 := by
    intro i hi
    have hmul : C * (w i).gcd (w (i + 1)) = C := by
      rw [← Nat.gcd_mul_left, hCw i (by omega), hCw (i + 1) (by omega), hcontent i (by omega)]
    exact Nat.eq_of_mul_eq_mul_left hC_pos (by simpa using hmul)
  have hw_rec : ∀ i < P, g i * w (i + 2) = w i + w (i + 1) := by
    intro i hi
    apply Nat.eq_of_mul_eq_mul_left hC_pos
    have hrec : g i * v (i + 2) = v i + v (i + 1) := (hrules i hi).2.1
    calc
      C * (g i * w (i + 2)) = g i * (C * w (i + 2)) := by ring
      _ = g i * v (i + 2) := by rw [hCw (i + 2) (by omega)]
      _ = v i + v (i + 1) := hrec
      _ = C * w i + C * w (i + 1) := by rw [hCw i (by omega), hCw (i + 1) (by omega)]
      _ = C * (w i + w (i + 1)) := by ring
  -- Every g i divides C
  have hg_dvd_C : ∀ i < P, g i ∣ C := by
    intro i hi
    have hk1 := hall_k i hi 1
    simp only [one_mul] at hk1
    have hd1 : g i ∣ b i + v i := hk1 ▸ Nat.gcd_dvd_left ..
    have hd2 : g i ∣ b (i + 1) + v (i + 1) := hk1 ▸ Nat.gcd_dvd_right ..
    have hv1 : g i ∣ v i := (Nat.dvd_add_right (Nat.gcd_dvd_left (b i) (b (i + 1)))).mp hd1
    have hv2 : g i ∣ v (i + 1) := (Nat.dvd_add_right (Nat.gcd_dvd_right (b i) (b (i + 1)))).mp hd2
    rw [← hcontent i (by omega)]
    exact Nat.dvd_gcd hv1 hv2
  -- Mixed parity propagates and forces an even divisor letter g i
  have hmix_all : ∀ i ≤ P, ¬ (Odd (b i) ∧ Odd (b (i + 1))) := by
    intro i hi
    induction i with
    | zero => exact hmix
    | succ i ih =>
      rintro ⟨hbi1, hbi2⟩
      have ho_g : Odd (g i) := hbi1.of_dvd_nat (Nat.gcd_dvd_right (b i) (b (i + 1)))
      have heq : g i * b (i + 2) = g i ^ 2 + b i + b (i + 1) := (hrules i (by omega)).1
      have hlhs : Odd (g i ^ 2 + b i + b (i + 1)) := heq ▸ ho_g.mul hbi2
      have hodd1 := Nat.odd_iff.mp hlhs
      have hodd2 := Nat.odd_iff.mp (ho_g.pow (n := 2))
      have hodd3 := Nat.odd_iff.mp hbi1
      exact ih (by omega) ⟨Nat.odd_iff.mpr (by omega), hbi1⟩
  have heven_g : ∃ i < P, 2 ∣ g i := by
    by_cases hP1 : P = 1
    · refine ⟨0, hP, ?_⟩
      have hw01 : w 1 = w 0 := by rw [← hwP, hP1]
      have hw20 : w 2 = w 0 := by rw [← hw01, ← hwP1, hP1]
      have hrec := hw_rec 0 hP
      rw [hw01, hw20] at hrec
      have hg0 : g 0 = 2 := by
        have hpos := hw_pos 0 (by omega)
        nlinarith
      rw [hg0]
    · by_contra hno
      push Not at hno
      have hodd_g : ∀ i < P, g i % 2 = 1 := by
        intro i hi
        have := hno i hi
        omega
      have heven_next : ∀ i < P, b (i + 2) % 2 = 0 := by
        intro i hi
        have hnot_both_even : ¬ (b i % 2 = 0 ∧ b (i + 1) % 2 = 0) := by
          rintro ⟨he1, he2⟩
          have hd : 2 ∣ g i := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he1) (Nat.dvd_of_mod_eq_zero he2)
          exact hno i hi hd
        have hnot_both_odd : ¬ (b i % 2 = 1 ∧ b (i + 1) % 2 = 1) := by
          rintro ⟨ho1, ho2⟩
          exact hmix_all i (by omega) ⟨Nat.odd_iff.mpr ho1, Nat.odd_iff.mpr ho2⟩
        have heq : g i * b (i + 2) = g i ^ 2 + b i + b (i + 1) := (hrules i hi).1
        have hg1 := hodd_g i hi
        have hg2 : (g i ^ 2) % 2 = 1 := by
          rw [pow_two, Nat.mul_mod, hg1]
        have hmul : (g i * b (i + 2)) % 2 = b (i + 2) % 2 := by
          rw [Nat.mul_mod, hg1, one_mul, Nat.mod_mod]
        have hsum : (g i ^ 2 + b i + b (i + 1)) % 2 = 0 := by omega
        omega
      have hb2 : b 2 % 2 = 0 := heven_next 0 hP
      have hb3 : b 3 % 2 = 0 := heven_next 1 (by omega)
      have hd23 : 2 ∣ g 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hb2) (Nat.dvd_of_mod_eq_zero hb3)
      by_cases hP2 : P = 2
      · rw [show g 2 = g P by rw [hP2], hgP] at hd23
        exact hno 0 hP hd23
      · exact hno 2 (by omega) hd23
  have h2_dvd_C : 2 ∣ C := by
    obtain ⟨i, hi, h2g⟩ := heven_g
    exact dvd_trans h2g (hg_dvd_C i hi)
  -- Scaled Wronskian d and e
  let d : ℕ → ℤ := fun i => (b i : ℤ) * (w (i + 1) : ℤ) - (b (i + 1) : ℤ) * (w i : ℤ)
  have hdP : d P = d 0 := by
    dsimp [d]
    rw [hbP, hbP1, hwP, hwP1, ← hCw 0 (by omega), ← hCw 1 (by omega)]
    push_cast
    ring
  have hg_dvd_d : ∀ i ≤ P, (g i : ℤ) ∣ d i := by
    intro i _
    have hd1 : (g i : ℤ) ∣ (b i : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)
    have hd2 : (g i : ℤ) ∣ (b (i + 1) : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)
    exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
  let e : ℕ → ℤ := fun i => d i / (g i : ℤ)
  have hge : ∀ i ≤ P, (g i : ℤ) * e i = d i := fun i hi =>
    Int.mul_ediv_cancel' (hg_dvd_d i hi)
  have heP : e P = e 0 := by
    dsimp [e]
    rw [hdP, hgP]
  have he_ne : ∀ i ≤ P, e i ≠ 0 := by
    intro i hi h0
    have hd0 : d i = 0 := by
      have := hge i hi
      rw [h0, mul_zero] at this
      exact this.symm
    have hidx : ∀ j < P, d j ≠ 0 := by
      intro j hj hdj
      have hcol : (b j : ℤ) * (v (j + 1) : ℤ) = (b (j + 1) : ℤ) * (v j : ℤ) := by
        rw [← hCw j (by omega), ← hCw (j + 1) (by omega)]
        push_cast
        dsimp [d] at hdj
        linear_combination (C : ℤ) * hdj
      have hvj0 : v j = 0 := coprime_cancel_mul_zero (hb_pos j (by omega)) hcol
        (by simpa using hall_k j hj 1)
      have := hv_pos j (by omega)
      omega
    by_cases hlt : i < P
    · exact hidx i hlt hd0
    · have hiP : i = P := by omega
      subst hiP
      rw [hdP] at hd0
      exact hidx 0 hP hd0
  -- Wronskian recurrence
  have he_rec : ∀ i < P, (g (i + 1) : ℤ) * e (i + 1) + e i = -(g i : ℤ) * (w (i + 1) : ℤ) := by
    intro i hi
    have hbrec : (g i : ℤ) * (b (i + 2) : ℤ) = (g i : ℤ) ^ 2 + (b i : ℤ) + (b (i + 1) : ℤ) := by
      exact_mod_cast (hrules i hi).1
    have hwrec : (g i : ℤ) * (w (i + 2) : ℤ) = (w i : ℤ) + (w (i + 1) : ℤ) := by
      exact_mod_cast hw_rec i hi
    have hdrec : (g i : ℤ) * d (i + 1) + d i = -((g i : ℤ) ^ 2) * (w (i + 1) : ℤ) := by
      dsimp [d]
      linear_combination (b (i + 1) : ℤ) * hwrec - (w (i + 1) : ℤ) * hbrec
    have hgi_ne : (g i : ℤ) ≠ 0 := by exact_mod_cast (hg_pos i (by omega)).ne'
    have hge1 := hge (i + 1) (by omega)
    have hge0 := hge i (by omega)
    apply mul_left_cancel₀ hgi_ne
    linear_combination hdrec + (g i : ℤ) * hge1 + hge0
  -- Prime smoothness
  have hsmooth : ∀ i < P, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ e i → p ∣ (C / g i) :=
    fun i hi _ hp hpe =>
      prime_smooth_step (hg_pos i (by omega)) rfl (hg_dvd_C i hi)
        (hCw i (by omega)) (hCw (i + 1) (by omega)) (hw_cop i hi)
        (hge i (by omega)) (hall_k i hi) hp hpe
  -- Strict product bound 2^P < ∏_{i < P} g i
  let W : ℕ := ∏ i ∈ Finset.range P, w i
  have hW_pos : 0 < W := Finset.prod_pos fun i hi => hw_pos i (by have := Finset.mem_range.mp hi; omega)
  have hW1 : ∏ i ∈ Finset.range P, w (i + 1) = W := prod_shift_one w P hP hwP
  have hW2 : ∏ i ∈ Finset.range P, w (i + 2) = W := prod_shift_two w P hP hwP hwP1
  have hprod_le : ∏ i ∈ Finset.range P, (4 * (w i * w (i + 1))) ≤
      ∏ i ∈ Finset.range P, (g i * w (i + 2)) ^ 2 := by
    refine Finset.prod_le_prod' fun i hi => ?_
    rw [hw_rec i (Finset.mem_range.mp hi)]
    exact amgm_nat (w i) (w (i + 1))
  have hLHS : ∏ i ∈ Finset.range P, (4 * (w i * w (i + 1))) = (2 ^ P * W) ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hW1]
    have h4 : (4 : ℕ) ^ P = (2 ^ P) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4]
    ring
  have hRHS : ∏ i ∈ Finset.range P, (g i * w (i + 2)) ^ 2 = ((∏ i ∈ Finset.range P, g i) * W) ^ 2 := by
    rw [Finset.prod_pow, Finset.prod_mul_distrib, hW2]
  have h2P_le : 2 ^ P ≤ ∏ i ∈ Finset.range P, g i := by
    rw [hLHS, hRHS] at hprod_le
    have hsq : 2 ^ P * W ≤ (∏ i ∈ Finset.range P, g i) * W := by
      by_contra hlt
      have hlt' : (∏ i ∈ Finset.range P, g i) * W < 2 ^ P * W := Nat.lt_of_not_ge hlt
      have hpow : ((∏ i ∈ Finset.range P, g i) * W) ^ 2 < (2 ^ P * W) ^ 2 :=
        Nat.pow_lt_pow_left hlt' (by norm_num)
      omega
    exact Nat.le_of_mul_le_mul_right hsq hW_pos
  have h2P_lt : 2 ^ P < ∏ i ∈ Finset.range P, g i := by
    apply Nat.lt_of_le_of_ne h2P_le
    intro heq
    have hprod_eq : ∏ i ∈ Finset.range P, (4 * (w i * w (i + 1))) =
        ∏ i ∈ Finset.range P, (g i * w (i + 2)) ^ 2 := by
      rw [hLHS, hRHS, heq]
    have hterm_eq := prod_eq_of_le
      (fun i hi => by rw [hw_rec i hi]; exact amgm_nat (w i) (w (i + 1)))
      (fun i hi => by
        have hw1 := hw_pos i (by omega)
        have hw2 := hw_pos (i + 1) (by omega)
        positivity)
      hprod_eq
    have hw_eq1 : ∀ i ≤ P + 1, w i = 1 := by
      have hw_adj : ∀ i < P, w i = w (i + 1) := by
        intro i hi
        have h := hterm_eq i hi
        rw [hw_rec i hi] at h
        exact amgm_nat_eq h
      have hw_one_lt : ∀ i < P, w i = 1 := by
        intro i hi
        have h := hw_cop i hi
        rw [← hw_adj i hi, Nat.gcd_self] at h
        exact h
      intro i hi
      by_cases hlt : i < P
      · exact hw_one_lt i hlt
      · by_cases hiP : i = P
        · rw [hiP, hwP]; exact hw_one_lt 0 hP
        · have hiP1 : i = P + 1 := by omega
          rw [hiP1, hwP1]
          by_cases hP1 : P = 1
          · rw [show w 1 = w P by rw [hP1], hwP]; exact hw_one_lt 0 hP
          · exact hw_one_lt 1 (by omega)
    have hg_eq2 : ∀ i ≤ P, g i = 2 := by
      intro i hi
      by_cases hlt : i < P
      · have hrec := hw_rec i hlt
        rw [hw_eq1 i (by omega), hw_eq1 (i + 1) (by omega), hw_eq1 (i + 2) (by omega)] at hrec
        omega
      · have hiP : i = P := by omega
        rw [hiP, hgP]
        have hrec := hw_rec 0 hP
        rw [hw_eq1 0 (by omega), hw_eq1 1 (by omega), hw_eq1 2 (by omega)] at hrec
        omega
    refine no_constant_two_wronskian hP heP fun i hi => ?_
    have h := he_rec i hi
    rw [hg_eq2 (i + 1) (by omega), hg_eq2 i (by omega), hw_eq1 (i + 1) (by omega)] at h
    simpa using h
  -- 3 ≤ P
  have hP3 : 3 ≤ P := by
    by_contra hlt3
    have hP12 : P = 1 ∨ P = 2 := by omega
    rcases hP12 with rfl | rfl
    · have hw01 : w 1 = w 0 := hwP
      have hw0 : w 0 = 1 := by
        have h := hw_cop 0 hP
        rw [hw01, Nat.gcd_self] at h
        exact h
      have hrec := hw_rec 0 hP
      rw [hwP1, hw01, hw0] at hrec
      have hg0 : g 0 = 2 := by omega
      simp [hg0] at h2P_lt
    · have hrec0 := hw_rec 0 (by omega)
      have hrec1 := hw_rec 1 (by omega)
      rw [hwP] at hrec0
      rw [show (1 : ℕ) + 2 = 2 + 1 by rfl, hwP1, hwP] at hrec1
      have hd0 : w 0 ∣ w 1 := by
        have h : w 0 ∣ w 0 + w 1 := ⟨g 0, by linarith⟩
        exact (Nat.dvd_add_right dvd_rfl).mp h
      have hd1 : w 1 ∣ w 0 := by
        have h : w 1 ∣ w 1 + w 0 := ⟨g 1, by linarith⟩
        exact (Nat.dvd_add_right dvd_rfl).mp h
      have heq01 : w 0 = w 1 := Nat.dvd_antisymm hd0 hd1
      have hw0 : w 0 = 1 := by
        have h := hw_cop 0 (by omega)
        rw [← heq01, Nat.gcd_self] at h
        exact h
      have hw1 : w 1 = 1 := by omega
      rw [hw0, hw1] at hrec0 hrec1
      have hg0 : g 0 = 2 := by omega
      have hg1 : g 1 = 2 := by omega
      simp [Finset.prod_range_succ, hg0, hg1] at h2P_lt
  -- Existence of a unit letter g i = 1
  have hunit_g : ∃ i < P, g i = 1 :=
    exists_unit_letter hP3 hw_pos hg_pos hwP hwP1 h2P_lt hw_cop hw_rec
  -- Exact telescoping identity for C in ℚ
  have htelescope : (C : ℚ) =
      -∑ i ∈ Finset.range P, ((g i : ℚ) * (e i : ℚ)) / ((w i : ℚ) * (w (i + 1) : ℚ)) :=
    telescope_content (by rw [hbP, hCw 0 (by omega)]) hwP hw_pos (fun i hi => hge i (by omega))
  by_cases hpos : ∃ i < P, 0 < e i
  · exact h2 P C g w e hP3 hC_pos h2_dvd_C hw_pos hg_pos he_ne
      hgP hwP hwP1 heP h2P_lt hunit_g heven_g
      (fun i hi => ⟨hw_cop i hi, hw_rec i hi⟩)
      he_rec hg_dvd_C hsmooth htelescope hpos
  · push Not at hpos
    refine h1 P C g w e hP3 hC_pos h2_dvd_C hw_pos hg_pos he_ne
      hgP hwP hwP1 heP h2P_lt hunit_g heven_g
      (fun i hi => ⟨hw_cop i hi, hw_rec i hi⟩)
      he_rec hg_dvd_C hsmooth htelescope fun i hi => ?_
    have hle : e i ≤ 0 := hpos i hi
    have hne : e i ≠ 0 := he_ne i (by omega)
    omega

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2
