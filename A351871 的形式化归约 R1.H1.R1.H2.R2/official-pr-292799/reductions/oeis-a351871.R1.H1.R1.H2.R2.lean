import OMAReductions.R_oeis_a351871_R1_H1_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Peak-aligned geometry, lower bound `≥ 13`, and explicit a priori height bound for odd A351871 cycles

Every positive odd cycle `(a_0, ..., a_{p-1})` of period `p > 0` for the A351871
recurrence satisfies three structural obstructions proved in full below:
1. **Uniform lower bound (`odd_cycle_term_ge_thirteen`)**: every term satisfies `13 ≤ a_i`.
2. **Peak-aligned rotation (`odd_cycle_peak_rotation`)**: rotating to a global peak
   produces a coprime odd pair `(a, b)` with `3 ≤ p`, global maximum `1 + a + b`,
   and `3 ≤ b.gcd (1 + a + b)`.
3. **Explicit a priori height bound (`cycle_peak_bound`)**: for every positive cycle
   of period `p > 0` (odd or mixed), every term satisfies `a_i ≤ 256 ^ (3 * 2 ^ p)`.
   The proof constructs a greedy active set `S ⊆ Fin p` of small factors
   `d_i = min(g_i, (a_i + a_{i+1}) / g_i)` with `K = ∏_{i ∈ S} (8 * d_i)`, applies
   Dirichlet's pigeonhole principle to `j ↦ (8 * d_i * ((j * a_{i+2}) % M)) / M`
   over `0 ≤ j ≤ K`, and derives a contradiction from the subharmonic inequality
   `d_i * Z(a_{i+2}) ≤ Z(a_i) + Z(a_{i+1})` at the maximum of `Z(a_i) / a_i`.

This reduces `OMA.R_oeis_a351871_R1_H1_R1.H2` to:
- `H1`: finite bounded-height exclusion of peak-aligned odd cycles of period `3 ≤ p ≤ 13`
  with peak `≤ 256 ^ (3 * 2 ^ p)`.
- `H2`: exclusion of peak-aligned odd cycles of period `14 ≤ p` with peak `≤ 256 ^ (3 * 2 ^ p)`.
-/

namespace OMA.R_oeis_a351871_R1_H1_R1_H2_R2

open OMA.S_oeis_a351871

private def out (a b : ℕ) : ℕ := a.gcd b + (a + b) / a.gcd b

private def smallFactor (a b : ℕ) : ℕ := min (a.gcd b) ((a + b) / a.gcd b)

private theorem state_shift (x y i k : ℕ) :
    st x y (i + k) = st (st x y i).1 (st x y i).2 k := by
  induction k with
  | zero => simp [st]
  | succ k ih => rw [Nat.add_succ, st, st, ih]

private theorem term_shift (x y i k : ℕ) :
    term x y (i + k) = term (st x y i).1 (st x y i).2 k :=
  congrArg Prod.fst (state_shift x y i k)

private theorem st_periodic {a b p : ℕ} (hcyc : st a b p = (a, b)) (k : ℕ) :
    st a b (k + p) = st a b k := by
  rw [Nat.add_comm, state_shift, hcyc]

private theorem term_periodic {a b p : ℕ} (hcyc : st a b p = (a, b)) (k : ℕ) :
    term a b (k + p) = term a b k :=
  congrArg Prod.fst (st_periodic hcyc k)

private theorem term_mod_periodic {a b p : ℕ} (hcyc : st a b p = (a, b)) (k : ℕ) :
    term a b (k % p) = term a b k := by
  have hshift : ∀ t r : ℕ, term a b (r + t * p) = term a b r := by
    intro t
    induction t with
    | zero => intro r; simp
    | succ t ih =>
      intro r
      rw [Nat.succ_mul, ← Nat.add_assoc, term_periodic hcyc, ih]
  have hdiv : k % p + (k / p) * p = k := by
    have := Nat.div_add_mod k p
    linarith [Nat.mul_comm p (k / p)]
  conv_rhs => rw [← hdiv]
  exact (hshift (k / p) (k % p)).symm

private theorem odd_out {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (out a b) := by
  have hg := ha.of_dvd_nat (Nat.gcd_dvd_left a b)
  have h1 : (a / a.gcd b) ∣ a := ⟨a.gcd b, (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm⟩
  have h2 : (b / a.gcd b) ∣ b := ⟨a.gcd b, (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm⟩
  have hqa := ha.of_dvd_nat h1
  have hqb := hb.of_dvd_nat h2
  unfold out
  rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)]
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hqa
  obtain ⟨w, hw⟩ := hqb
  exact ⟨u + v + w + 1, by omega⟩

private theorem odd_states {a b : ℕ} (ha : Odd a) (hb : Odd b) (k : ℕ) :
    Odd (st a b k).1 ∧ Odd (st a b k).2 := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih => exact ⟨ih.2, odd_out ih.1 ih.2⟩

private theorem term_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 < term a b k ∧ 0 < term a b (k + 1) := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change 0 < (st a b k).1.gcd (st a b k).2 +
      ((st a b k).1 + (st a b k).2) / (st a b k).1.gcd (st a b k).2
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem smallFactor_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < smallFactor a b := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hle : a.gcd b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hq : 0 < (a + b) / a.gcd b := Nat.div_pos (by omega) hg
  exact lt_min hg hq

private theorem smallFactor_rec (a b : ℕ) :
    smallFactor a b * out a b = smallFactor a b ^ 2 + a + b := by
  let g := a.gcd b
  let q := (a + b) / g
  have hmul : g * q = a + b :=
    Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  change min g q * (g + q) = min g q ^ 2 + a + b
  rcases le_total g q with h | h
  · rw [min_eq_left h]
    calc g * (g + q) = g ^ 2 + g * q := by ring
      _ = g ^ 2 + a + b := by omega
  · rw [min_eq_right h]
    calc q * (g + q) = q ^ 2 + g * q := by ring
      _ = q ^ 2 + a + b := by omega

private theorem smallFactor_sq_le (a b : ℕ) :
    smallFactor a b ^ 2 ≤ a + b := by
  let g := a.gcd b
  let q := (a + b) / g
  have hmul : g * q = a + b :=
    Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  change min g q ^ 2 ≤ a + b
  rw [← hmul, sq]
  exact Nat.mul_le_mul (min_le_left g q) (min_le_right g q)

private theorem odd_min_predecessor_ge_thirteen {m a b : ℕ}
    (ha : Odd a) (hb : Odd b) (hma : m ≤ a) (hmb : m ≤ b) (hout : out a b = m) :
    13 ≤ m := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  have hg_odd : Odd g := ha.of_dvd_nat (Nat.gcd_dvd_left a b)
  have hu_odd : Odd u := ha.of_dvd_nat ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm⟩
  have hv_odd : Odd v := hb.of_dvd_nat ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm⟩
  have hga : u * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb : v * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hm_eq : g + u + v = m := by
    have hdiv : (a + b) / g = u + v := Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)
    change g + (a + b) / g = m at hout
    omega
  have hg_pos : 0 < g := hg_odd.pos
  have hu_pos : 0 < u := hu_odd.pos
  have hv_pos : 0 < v := hv_odd.pos
  have hgu : m ≤ u * g := by omega
  have hgv : m ≤ v * g := by omega
  have hg_ne1 : g ≠ 1 := by
    intro hg1
    rw [hg1] at hm_eq hgu hgv
    omega
  have hg3 : 3 ≤ g := by
    have := Nat.odd_iff.mp hg_odd
    omega
  have hu3 : 3 ≤ u := by
    have := Nat.odd_iff.mp hu_odd
    by_contra! hlt
    have hu1 : u = 1 := by omega
    rw [hu1, one_mul] at hgu
    omega
  have hv3 : 3 ≤ v := by
    have := Nat.odd_iff.mp hv_odd
    by_contra! hlt
    have hv1 : v = 1 := by omega
    rw [hv1, one_mul] at hgv
    omega
  have huv_ne : u ≠ v := by
    intro heq
    have hab : a = b := by rw [← hga, ← hgb, heq]
    have hg_eq_a : g = a := by
      dsimp [g]
      rw [hab, Nat.gcd_self]
    have hmul : u * g = 1 * g := by omega
    have hu1 : u = 1 := Nat.eq_of_mul_eq_mul_right hg_pos hmul
    omega
  rcases eq_or_lt_of_le hg3 with hg_eq3 | hg_gt3
  · have hg3' : g = 3 := hg_eq3.symm
    rw [hg3'] at hm_eq hgu hgv
    have hu5 : 5 ≤ u := by
      have := Nat.odd_iff.mp hu_odd
      have := Nat.odd_iff.mp hv_odd
      by_contra! hlt
      have hu3' : u = 3 := by omega
      omega
    have hv5 : 5 ≤ v := by
      have := Nat.odd_iff.mp hu_odd
      have := Nat.odd_iff.mp hv_odd
      by_contra! hlt
      have hv3' : v = 3 := by omega
      omega
    have := Nat.odd_iff.mp hu_odd
    have := Nat.odd_iff.mp hv_odd
    omega
  · have hg5 : 5 ≤ g := by
      have := Nat.odd_iff.mp hg_odd
      omega
    have := Nat.odd_iff.mp hu_odd
    have := Nat.odd_iff.mp hv_odd
    omega

/-- Every term in a positive odd cycle of A351871 is at least `13`. -/
theorem odd_cycle_term_ge_thirteen {a b p : ℕ} (hp : 0 < p)
    (ha : Odd a) (hb : Odd b) (hcyc : st a b p = (a, b)) (k : ℕ) :
    13 ≤ term a b k := by
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin p => term a b i.1) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hle_all : ∀ n, term a b m.1 ≤ term a b n := by
    intro n
    rw [← term_mod_periodic hcyc n]
    exact hm_min ⟨n % p, Nat.mod_lt n hp⟩ (Finset.mem_univ _)
  let prev := (m.1 + 2 * p - 2) % p
  have hprev2 : (prev + 2) % p = m.1 := by
    have hm_lt : m.1 < p := m.2
    have h1 : (m.1 + 2 * p - 2) % p + 2 ≡ (m.1 + 2 * p - 2) + 2 [MOD p] :=
      (Nat.mod_modEq _ p).add_right 2
    have h2 : (m.1 + 2 * p - 2) + 2 = m.1 + 2 * p := by omega
    rw [h2] at h1
    change (prev + 2) % p = (m.1 + 2 * p) % p at h1
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
  have hout : out (term a b prev) (term a b (prev + 1)) = term a b m.1 := by
    have hstep : out (term a b prev) (term a b (prev + 1)) = term a b (prev + 2) := rfl
    rw [hstep, ← term_mod_periodic hcyc (prev + 2), hprev2]
  have hodd := odd_states ha hb prev
  have h13 : 13 ≤ term a b m.1 :=
    odd_min_predecessor_ge_thirteen hodd.1 hodd.2 (hle_all prev) (hle_all (prev + 1)) hout
  exact le_trans h13 (hle_all k)

/-- Every positive odd cycle can be rotated to a coprime odd pair `(a', b')`
such that `1 + a' + b'` is the global peak, `3 ≤ b'.gcd (1 + a' + b')`, and `3 ≤ p`. -/
theorem odd_cycle_peak_rotation {a b p : ℕ} (hp : 0 < p)
    (ha : Odd a) (hb : Odd b) (hcyc : st a b p = (a, b)) :
    ∃ a' b' : ℕ, Odd a' ∧ Odd b' ∧ 13 ≤ a' ∧ 13 ≤ b' ∧ a'.gcd b' = 1 ∧
      3 ≤ p ∧ 3 ≤ b'.gcd (1 + a' + b') ∧
      (∀ k, term a' b' k ≤ 1 + a' + b') ∧ st a' b' p = (a', b') := by
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin p => term a b i.1) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hmax_all : ∀ n, term a b n ≤ term a b m.1 := by
    intro n
    rw [← term_mod_periodic hcyc n]
    exact hm_max ⟨n % p, Nat.mod_lt n hp⟩ (Finset.mem_univ _)
  let s := (m.1 + 2 * p - 2) % p
  let a' := (st a b s).1
  let b' := (st a b s).2
  have hcyc' : st a' b' p = (a', b') := by
    have h1 : st a b (s + p) = st a b s := st_periodic hcyc s
    rw [state_shift] at h1
    exact h1.trans (Prod.eta _).symm
  have hterm' : ∀ k, term a' b' k = term a b (s + k) := fun k => (term_shift a b s k).symm
  have hs2 : (s + 2) % p = m.1 := by
    have hm_lt : m.1 < p := m.2
    have h1 : (m.1 + 2 * p - 2) % p + 2 ≡ (m.1 + 2 * p - 2) + 2 [MOD p] :=
      (Nat.mod_modEq _ p).add_right 2
    have h2 : (m.1 + 2 * p - 2) + 2 = m.1 + 2 * p := by omega
    rw [h2] at h1
    change (s + 2) % p = (m.1 + 2 * p) % p at h1
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
  have hpeak_eq : term a' b' 2 = term a b m.1 := by
    rw [hterm' 2, ← term_mod_periodic hcyc (s + 2), hs2]
  have hpeak_all : ∀ k, term a' b' k ≤ term a' b' 2 := by
    intro k
    rw [hpeak_eq, hterm' k]
    exact hmax_all (s + k)
  have hodd' := odd_states ha hb s
  have ha' : Odd a' := hodd'.1
  have hb' : Odd b' := hodd'.2
  have ha13 : 13 ≤ a' := by
    change 13 ≤ term a' b' 0
    exact odd_cycle_term_ge_thirteen hp ha' hb' hcyc' 0
  have hb13 : 13 ≤ b' := by
    change 13 ≤ term a' b' 1
    exact odd_cycle_term_ge_thirteen hp ha' hb' hcyc' 1
  have hcop : a'.gcd b' = 1 := by
    by_contra hne1
    by_cases heq : a' = b'
    · have h2 : term a' b' 2 = a' + 2 := by
        change a'.gcd b' + (a' + b') / a'.gcd b' = a' + 2
        rw [heq, Nat.gcd_self, Nat.add_div_of_dvd_right dvd_rfl, Nat.div_self hb'.pos]
      have hg2 : b'.gcd (a' + 2) = 1 := by
        rw [← heq, add_comm a' 2, Nat.gcd_add_self_right]
        have hodd_g := ha'.of_dvd_nat (Nat.gcd_dvd_left a' 2)
        have hle2 := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right a' 2)
        have := Nat.odd_iff.mp hodd_g
        omega
      have h3 : term a' b' 3 = 1 + b' + (a' + 2) := by
        change b'.gcd (term a' b' 2) + (b' + term a' b' 2) / b'.gcd (term a' b' 2) = _
        rw [h2, hg2, Nat.div_one]
        omega
      have hle := hpeak_all 3
      omega
    · have hc := OMA.R_oeis_a351871_R1_H1_R1.contract ha' hb' heq hne1
      have hmax_le : max a' b' ≤ term a' b' 2 := max_le (hpeak_all 0) (hpeak_all 1)
      have hpos2 : 0 < term a' b' 2 := by omega
      change 9 * term a' b' 2 ≤ 7 * max a' b' at hc
      omega
  have hpeak_val : term a' b' 2 = 1 + a' + b' := by
    change a'.gcd b' + (a' + b') / a'.gcd b' = 1 + a' + b'
    rw [hcop, Nat.div_one]
    omega
  have hgcd_next : 3 ≤ b'.gcd (1 + a' + b') := by
    have hodd_g := hb'.of_dvd_nat (Nat.gcd_dvd_left b' (1 + a' + b'))
    have hne1 : b'.gcd (1 + a' + b') ≠ 1 := by
      intro hg1
      have h3 : term a' b' 3 = 1 + b' + (1 + a' + b') := by
        change b'.gcd (term a' b' 2) + (b' + term a' b' 2) / b'.gcd (term a' b' 2) = _
        rw [hpeak_val, hg1, Nat.div_one]
        omega
      have hle := hpeak_all 3
      rw [hpeak_val] at hle
      omega
    have := Nat.odd_iff.mp hodd_g
    omega
  have hp3 : 3 ≤ p := by
    by_contra! hlt
    have h12 : p = 1 ∨ p = 2 := by omega
    rcases h12 with hp1 | hp2
    · have h01 : term a' b' 1 = term a' b' 0 := by
        have := term_periodic hcyc' 0
        rwa [Nat.zero_add, hp1] at this
      change b' = a' at h01
      rw [h01, Nat.gcd_self] at hcop
      omega
    · have h02 : term a' b' 2 = term a' b' 0 := by
        have := term_periodic hcyc' 0
        rwa [Nat.zero_add, hp2] at this
      change term a' b' 2 = a' at h02
      omega
  refine ⟨a', b', ha', hb', ha13, hb13, hcop, hp3, hgcd_next, ?_, hcyc'⟩
  intro k
  rw [← hpeak_val]
  exact hpeak_all k

private theorem exists_active_set {p : ℕ} (d : Fin p → ℕ) :
    ∃ S : Finset (Fin p),
      256 * (∏ i ∈ S, (8 * d i)) ≤ 256 ^ (2 ^ S.card) ∧
      ∀ i : Fin p, i ∉ S → 32 * (∏ j ∈ S, (8 * d j)) < d i := by
  suffices h : ∀ r : ℕ, ∀ S : Finset (Fin p),
      p - S.card ≤ r →
      256 * (∏ i ∈ S, (8 * d i)) ≤ 256 ^ (2 ^ S.card) →
      ∃ T : Finset (Fin p),
        256 * (∏ i ∈ T, (8 * d i)) ≤ 256 ^ (2 ^ T.card) ∧
        ∀ i : Fin p, i ∉ T → 32 * (∏ j ∈ T, (8 * d j)) < d i by
    exact h p ∅ (by simp) (by norm_num)
  intro r
  induction r with
  | zero =>
    intro S hr hK
    refine ⟨S, hK, fun i hi => ?_⟩
    have hcard : S.card < p := by
      have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (by
        intro huniv
        exact hi (huniv ▸ Finset.mem_univ i))
      simpa using Finset.card_lt_card hsub
    omega
  | succ r ih =>
    intro S hr hK
    let K := ∏ i ∈ S, (8 * d i)
    by_cases hdone : ∀ i : Fin p, i ∉ S → 32 * K < d i
    · exact ⟨S, hK, hdone⟩
    · push Not at hdone
      obtain ⟨i, hi, hdi⟩ := hdone
      let S' := insert i S
      have hcard' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hi
      have hK' : ∏ j ∈ S', (8 * d j) = (8 * d i) * K := Finset.prod_insert hi
      have hstep : 256 * (∏ j ∈ S', (8 * d j)) ≤ 256 ^ (2 ^ S'.card) := by
        rw [hK', hcard', pow_succ, pow_mul]
        have h1 : 256 * ((8 * d i) * K) ≤ (256 * K) ^ 2 := by
          have h2 : 8 * d i ≤ 256 * K := by omega
          calc 256 * ((8 * d i) * K) = (8 * d i) * (256 * K) := by ring
            _ ≤ (256 * K) * (256 * K) := Nat.mul_le_mul_right _ h2
            _ = (256 * K) ^ 2 := (sq _).symm
        exact le_trans h1 (Nat.pow_le_pow_left hK 2)
      have hlt_card : S.card < p := by
        have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (by
          intro huniv
          exact hi (huniv ▸ Finset.mem_univ i))
        simpa using Finset.card_lt_card hsub
      exact ih S' (by omega) hstep

private theorem subharm_active_step {M d j l X0 X1 X2 Z0 Z1 Z2 r0 r1 r2 s0 s1 s2 : ℤ}
    (hM : 0 < M)
    (hrec : d * X2 = d ^ 2 + X0 + X1)
    (hz2 : M * Z2 = (j - l) * X2 - r2 + s2)
    (hz0 : M * Z0 = (j - l) * X0 - r0 + s0)
    (hz1 : M * Z1 = (j - l) * X1 - r1 + s1)
    (he2 : -M < 8 * d * (r2 - s2))
    (he0 : 8 * (r0 - s0) < M)
    (he1 : 8 * (r1 - s1) < M)
    (hquad : 8 * (j - l) * d ^ 2 < M) :
    d * Z2 ≤ Z0 + Z1 := by
  have hident : 8 * M * (d * Z2 - Z0 - Z1) =
      8 * (j - l) * d ^ 2 - 8 * d * (r2 - s2) + 8 * (r0 - s0) + 8 * (r1 - s1) := by
    linear_combination 8 * d * hz2 - 8 * hz0 - 8 * hz1 + 8 * (j - l) * hrec
  have hltM : 8 * M * (d * Z2 - Z0 - Z1) < 8 * M * 1 := by
    linarith
  have h8M : 0 < 8 * M := by linarith
  have hlt1 : d * Z2 - Z0 - Z1 < 1 := lt_of_mul_lt_mul_left hltM h8M.le
  omega

/-- Explicit a priori height bound for every positive cycle of period `p > 0`:
every term satisfies `term a b k ≤ 256 ^ (3 * 2 ^ p)`. -/
theorem cycle_peak_bound {a b p : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hcyc : st a b p = (a, b)) (k : ℕ) :
    term a b k ≤ 256 ^ (3 * 2 ^ p) := by
  let X : ℕ → ℕ := term a b
  have hX_pos : ∀ n, 0 < X n := fun n => (term_pos ha hb n).1
  have hX_mod : ∀ n, X (n % p) = X n := term_mod_periodic hcyc
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin p => X i.1) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let M : ℕ := X i₀.1
  have hM_ge : ∀ n, X n ≤ M := fun n => by
    rw [← hX_mod n]
    exact hi₀_max ⟨n % p, Nat.mod_lt n hp⟩ (Finset.mem_univ _)
  have hM_pos : 0 < M := hX_pos i₀.1
  suffices hM_le : M ≤ 256 ^ (3 * 2 ^ p) from le_trans (hM_ge k) hM_le
  let d : Fin p → ℕ := fun i => smallFactor (X i.1) (X (i.1 + 1))
  have hd_pos : ∀ i : Fin p, 0 < d i := fun i => smallFactor_pos (hX_pos i.1) (hX_pos (i.1 + 1))
  obtain ⟨S, hSK, hS_out⟩ := exists_active_set d
  let K : ℕ := ∏ i ∈ S, (8 * d i)
  have hK_pos : 0 < K := Finset.prod_pos fun i _ => by have := hd_pos i; omega
  have hK_le : 4 * K ^ 3 ≤ 256 ^ (3 * 2 ^ p) := by
    have hcard_le : S.card ≤ p := by
      have := Finset.card_le_univ S
      simpa using this
    have hpow_le : 256 ^ (2 ^ S.card) ≤ 256 ^ (2 ^ p) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hcard_le)
    have h1 : 256 * K ≤ 256 ^ (2 ^ p) := le_trans hSK hpow_le
    have h2 : 4 * K ^ 3 ≤ (256 * K) ^ 3 := by
      have : (256 * K) ^ 3 = 16777216 * K ^ 3 := by ring
      omega
    have h3 : (256 * K) ^ 3 ≤ 256 ^ (3 * 2 ^ p) := by
      rw [Nat.mul_comm 3 (2 ^ p), pow_mul]
      exact Nat.pow_le_pow_left h1 3
    exact le_trans h2 h3
  by_contra! hM_big
  have h4K3 : 4 * K ^ 3 < M := lt_of_le_of_lt hK_le hM_big
  let bin : Fin (K + 1) → (∀ i : {i : Fin p // i ∈ S}, Fin (8 * d i.1)) :=
    fun j i => ⟨(8 * d i.1 * ((j.1 * X (i.1.1 + 2)) % M)) / M, by
      apply Nat.div_lt_of_lt_mul
      have hmod : (j.1 * X (i.1.1 + 2)) % M < M := Nat.mod_lt _ hM_pos
      have hd8 : 0 < 8 * d i.1 := by have := hd_pos i.1; omega
      have hlt := Nat.mul_lt_mul_of_pos_left hmod hd8
      linarith⟩
  have hcard_lt : Fintype.card (∀ i : {i : Fin p // i ∈ S}, Fin (8 * d i.1)) <
      Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    have hprod : (∏ i : {i : Fin p // i ∈ S}, (8 * d i.1)) = K := by
      dsimp [K]
      exact Finset.prod_coe_sort S (fun i => 8 * d i)
    rw [hprod]
    omega
  obtain ⟨j₁, j₂, hj_ne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard_lt
  let l := min j₁.1 j₂.1
  let j := max j₁.1 j₂.1
  have hlj : l < j := by
    have hne : j₁.1 ≠ j₂.1 := fun h => hj_ne (Fin.ext h)
    dsimp [l, j]
    omega
  have hjK : j ≤ K := by
    dsimp [j]
    have h1 := j₁.2
    have h2 := j₂.2
    omega
  have hbin_same : ∀ i : Fin p, i ∈ S →
      (8 * d i * ((j * X (i.1 + 2)) % M)) / M = (8 * d i * ((l * X (i.1 + 2)) % M)) / M := by
    intro i hi
    have h := congrFun hbin_eq ⟨i, hi⟩
    have hval := congrArg Fin.val h
    change (8 * d i * ((j₁.1 * X (i.1 + 2)) % M)) / M =
      (8 * d i * ((j₂.1 * X (i.1 + 2)) % M)) / M at hval
    rcases le_total j₁.1 j₂.1 with hle | hle
    · rw [show l = j₁.1 from min_eq_left hle, show j = j₂.1 from max_eq_right hle]
      exact hval.symm
    · rw [show l = j₂.1 from min_eq_right hle, show j = j₁.1 from max_eq_left hle]
      exact hval
  let Z : ℕ → ℕ := fun x => (j * x) / M - (l * x) / M
  have hZ_eq : ∀ x : ℕ, (M : ℤ) * (Z x : ℤ) =
      ((j : ℤ) - (l : ℤ)) * (x : ℤ) - (((j * x) % M : ℕ) : ℤ) + (((l * x) % M : ℕ) : ℤ) := by
    intro x
    have hle : (l * x) / M ≤ (j * x) / M :=
      Nat.div_le_div_right (Nat.mul_le_mul_right x hlj.le)
    have h1 : (M : ℤ) * (((j * x) / M : ℕ) : ℤ) + (((j * x) % M : ℕ) : ℤ) = (j : ℤ) * (x : ℤ) := by
      have := Nat.div_add_mod (j * x) M
      exact_mod_cast this
    have h2 : (M : ℤ) * (((l * x) / M : ℕ) : ℤ) + (((l * x) % M : ℕ) : ℤ) = (l : ℤ) * (x : ℤ) := by
      have := Nat.div_add_mod (l * x) M
      exact_mod_cast this
    have hsub : (Z x : ℤ) = (((j * x) / M : ℕ) : ℤ) - (((l * x) / M : ℕ) : ℤ) := by
      dsimp [Z]
      exact Nat.cast_sub hle
    rw [hsub]
    linarith
  have herr_active : ∀ i : Fin p, i ∈ S →
      -(M : ℤ) < 8 * (d i : ℤ) * ((((j * X (i.1 + 2)) % M : ℕ) : ℤ) - (((l * X (i.1 + 2)) % M : ℕ) : ℤ)) ∧
      8 * (d i : ℤ) * ((((j * X (i.1 + 2)) % M : ℕ) : ℤ) - (((l * X (i.1 + 2)) % M : ℕ) : ℤ)) < (M : ℤ) := by
    intro i hi
    let r := (j * X (i.1 + 2)) % M
    let s := (l * X (i.1 + 2)) % M
    let q := (8 * d i * r) / M
    have hq : (8 * d i * s) / M = q := (hbin_same i hi).symm
    have hr1 : M * q ≤ 8 * d i * r := Nat.mul_div_le (8 * d i * r) M
    have hr2 : 8 * d i * r < M * (q + 1) := by
      have := Nat.div_add_mod (8 * d i * r) M
      have hmod := Nat.mod_lt (8 * d i * r) hM_pos
      change M * q + (8 * d i * r) % M = 8 * d i * r at this
      linarith
    have hs1 : M * q ≤ 8 * d i * s := by rw [← hq]; exact Nat.mul_div_le (8 * d i * s) M
    have hs2 : 8 * d i * s < M * (q + 1) := by
      have := Nat.div_add_mod (8 * d i * s) M
      have hmod := Nat.mod_lt (8 * d i * s) hM_pos
      rw [hq] at this
      linarith
    constructor <;> (have : (M : ℤ) * (q : ℤ) ≤ 8 * (d i : ℤ) * (r : ℤ) := by exact_mod_cast hr1
                     have : 8 * (d i : ℤ) * (r : ℤ) < (M : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hr2
                     have : (M : ℤ) * (q : ℤ) ≤ 8 * (d i : ℤ) * (s : ℤ) := by exact_mod_cast hs1
                     have : 8 * (d i : ℤ) * (s : ℤ) < (M : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hs2
                     linarith)
  have hout_small : ∀ i : Fin p, i ∉ S → 8 * j * X (i.1 + 2) < M := by
    intro i hi
    have hd_big : 32 * K < d i := hS_out i hi
    have hrec : d i * X (i.1 + 2) = d i ^ 2 + X i.1 + X (i.1 + 1) :=
      smallFactor_rec (X i.1) (X (i.1 + 1))
    have hsq : d i ^ 2 ≤ X i.1 + X (i.1 + 1) :=
      smallFactor_sq_le (X i.1) (X (i.1 + 1))
    have hle4M : d i * X (i.1 + 2) ≤ 4 * M := by
      have h1 := hM_ge i.1
      have h2 := hM_ge (i.1 + 1)
      omega
    have hlt : 32 * K * X (i.1 + 2) < d i * X (i.1 + 2) :=
      Nat.mul_lt_mul_of_pos_right hd_big (hX_pos (i.1 + 2))
    have h8K : 8 * K * X (i.1 + 2) < M := by
      have hmul4 : 32 * K * X (i.1 + 2) = 4 * (8 * K * X (i.1 + 2)) := by ring
      omega
    have hj_le : 8 * j * X (i.1 + 2) ≤ 8 * K * X (i.1 + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hjK)
    omega
  have herr_all : ∀ n : ℕ,
      -(M : ℤ) < 8 * ((((j * X n) % M : ℕ) : ℤ) - (((l * X n) % M : ℕ) : ℤ)) ∧
      8 * ((((j * X n) % M : ℕ) : ℤ) - (((l * X n) % M : ℕ) : ℤ)) < (M : ℤ) := by
    intro n
    let i : Fin p := ⟨(n + 2 * p - 2) % p, Nat.mod_lt _ hp⟩
    have hi2 : X (i.1 + 2) = X n := by
      have h1 : (n + 2 * p - 2) % p + 2 ≡ (n + 2 * p - 2) + 2 [MOD p] :=
        (Nat.mod_modEq _ p).add_right 2
      have h2 : (n + 2 * p - 2) + 2 = n + 2 * p := by omega
      rw [h2] at h1
      change (i.1 + 2) % p = (n + 2 * p) % p at h1
      rw [← hX_mod (i.1 + 2), h1, Nat.add_mul_mod_self_right, hX_mod]
    rw [← hi2]
    by_cases hiS : i ∈ S
    · obtain ⟨hlo, hhi⟩ := herr_active i hiS
      have hdi1 : (1 : ℤ) ≤ (d i : ℤ) := by exact_mod_cast hd_pos i
      let diff : ℤ := (((j * X (i.1 + 2)) % M : ℕ) : ℤ) - (((l * X (i.1 + 2)) % M : ℕ) : ℤ)
      change -(M : ℤ) < 8 * (d i : ℤ) * diff at hlo
      change 8 * (d i : ℤ) * diff < (M : ℤ) at hhi
      change -(M : ℤ) < 8 * diff ∧ 8 * diff < (M : ℤ)
      constructor
      · by_cases hd0 : 0 ≤ diff
        · linarith
        · nlinarith
      · by_cases hd0 : 0 ≤ diff
        · nlinarith
        · linarith
    · have hsmall := hout_small i hiS
      have h8j : 8 * j * X (i.1 + 2) = 8 * (j * X (i.1 + 2)) := by ring
      have hj_lt : j * X (i.1 + 2) < M := by omega
      have hl_lt : l * X (i.1 + 2) < M := by
        have : l * X (i.1 + 2) ≤ j * X (i.1 + 2) := Nat.mul_le_mul_right _ hlj.le
        omega
      rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hl_lt]
      push_cast
      have hsmall' : 8 * (j : ℤ) * (X (i.1 + 2) : ℤ) < (M : ℤ) := by exact_mod_cast hsmall
      have hnn1 : (0 : ℤ) ≤ (l : ℤ) * (X (i.1 + 2) : ℤ) := by positivity
      have hle_jl : (l : ℤ) * (X (i.1 + 2) : ℤ) ≤ (j : ℤ) * (X (i.1 + 2) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right (X (i.1 + 2)) hlj.le
      constructor <;> linarith
  have hsubharm : ∀ i : Fin p, d i * Z (X (i.1 + 2)) ≤ Z (X i.1) + Z (X (i.1 + 1)) := by
    intro i
    by_cases hiS : i ∈ S
    · have hdvd : 8 * d i ∣ K := Finset.dvd_prod_of_mem (fun m => 8 * d m) hiS
      have h8d_le : 8 * d i ≤ K := Nat.le_of_dvd hK_pos hdvd
      have hquad : 8 * (j - l) * (d i) ^ 2 < M := by
        have h1 : (j - l) ≤ K := by omega
        have h2 : 64 * (d i) ^ 2 ≤ K ^ 2 := by
          have : (8 * d i) ^ 2 = 64 * (d i) ^ 2 := by ring
          rw [← this]
          exact Nat.pow_le_pow_left h8d_le 2
        have h3 : 64 * ((j - l) * (d i) ^ 2) ≤ K ^ 3 := by
          calc 64 * ((j - l) * (d i) ^ 2) = (j - l) * (64 * (d i) ^ 2) := by ring
            _ ≤ K * K ^ 2 := Nat.mul_le_mul h1 h2
            _ = K ^ 3 := by ring
        have h4 : 8 * (j - l) * (d i) ^ 2 ≤ 64 * ((j - l) * (d i) ^ 2) := by
          have : 64 * ((j - l) * (d i) ^ 2) = 8 * (8 * (j - l) * (d i) ^ 2) := by ring
          omega
        omega
      have hrec : (d i : ℤ) * (X (i.1 + 2) : ℤ) =
          (d i : ℤ) ^ 2 + (X i.1 : ℤ) + (X (i.1 + 1) : ℤ) := by
        exact_mod_cast smallFactor_rec (X i.1) (X (i.1 + 1))
      have hquad' : 8 * ((j : ℤ) - (l : ℤ)) * (d i : ℤ) ^ 2 < (M : ℤ) := by
        have hsub : ((j - l : ℕ) : ℤ) = (j : ℤ) - (l : ℤ) := Nat.cast_sub hlj.le
        rw [← hsub]
        exact_mod_cast hquad
      have hle0 := subharm_active_step
        (by exact_mod_cast hM_pos) hrec
        (hZ_eq (X (i.1 + 2))) (hZ_eq (X i.1)) (hZ_eq (X (i.1 + 1)))
        (herr_active i hiS).1 (herr_all i.1).2 (herr_all (i.1 + 1)).2 hquad'
      exact_mod_cast hle0
    · have hsmall := hout_small i hiS
      have h8j : 8 * j * X (i.1 + 2) = 8 * (j * X (i.1 + 2)) := by ring
      have hj_lt : j * X (i.1 + 2) < M := by omega
      have hZ0 : Z (X (i.1 + 2)) = 0 := by
        dsimp [Z]
        rw [Nat.div_eq_of_lt hj_lt, Nat.zero_sub]
      rw [hZ0, Nat.mul_zero]
      exact Nat.zero_le _
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin p => (Z (X i.1) : ℚ) / (X i.1 : ℚ)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hZm_pos : 0 < Z (X m.1) := by
    have hZi0 : Z (X i₀.1) = j - l := by
      change (j * M) / M - (l * M) / M = j - l
      rw [Nat.mul_div_cancel j hM_pos, Nat.mul_div_cancel l hM_pos]
    have hge := hm_max i₀ (Finset.mem_univ i₀)
    have hpos_i0 : (0 : ℚ) < (Z (X i₀.1) : ℚ) / (X i₀.1 : ℚ) := by
      rw [hZi0]
      have h1 : (0 : ℚ) < ((j - l : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < j - l)
      have h2 : (0 : ℚ) < (X i₀.1 : ℚ) := by exact_mod_cast hX_pos i₀.1
      exact div_pos h1 h2
    have hpos_m : (0 : ℚ) < (Z (X m.1) : ℚ) / (X m.1 : ℚ) := lt_of_lt_of_le hpos_i0 hge
    have hXm_pos : (0 : ℚ) < (X m.1 : ℚ) := by exact_mod_cast hX_pos m.1
    have hZm_q : (0 : ℚ) < (Z (X m.1) : ℚ) := by
      by_contra! hle
      have : (Z (X m.1) : ℚ) / (X m.1 : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hXm_pos.le
      linarith
    exact_mod_cast hZm_q
  let i : Fin p := ⟨(m.1 + 2 * p - 2) % p, Nat.mod_lt _ hp⟩
  have hi2 : X (i.1 + 2) = X m.1 := by
    have h1 : (m.1 + 2 * p - 2) % p + 2 ≡ (m.1 + 2 * p - 2) + 2 [MOD p] :=
      (Nat.mod_modEq _ p).add_right 2
    have h2 : (m.1 + 2 * p - 2) + 2 = m.1 + 2 * p := by omega
    rw [h2] at h1
    change (i.1 + 2) % p = (m.1 + 2 * p) % p at h1
    rw [← hX_mod (i.1 + 2), h1, Nat.add_mul_mod_self_right, hX_mod]
  have hcross : ∀ n : ℕ, Z (X n) * X m.1 ≤ Z (X m.1) * X n := by
    intro n
    rw [← hX_mod n]
    let r : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    have hge := hm_max r (Finset.mem_univ r)
    have hXr : (0 : ℚ) < (X r.1 : ℚ) := by exact_mod_cast hX_pos r.1
    have hXm : (0 : ℚ) < (X m.1 : ℚ) := by exact_mod_cast hX_pos m.1
    have hq : (Z (X r.1) : ℚ) * (X m.1 : ℚ) ≤ (Z (X m.1) : ℚ) * (X r.1 : ℚ) :=
      (div_le_div_iff₀ hXr hXm).mp hge
    exact_mod_cast hq
  have hsub := hsubharm i
  rw [hi2] at hsub
  have hmul : d i * Z (X m.1) * X m.1 ≤ Z (X m.1) * (X i.1 + X (i.1 + 1)) := by
    calc d i * Z (X m.1) * X m.1
        ≤ (Z (X i.1) + Z (X (i.1 + 1))) * X m.1 := Nat.mul_le_mul_right _ hsub
      _ = Z (X i.1) * X m.1 + Z (X (i.1 + 1)) * X m.1 := Nat.add_mul _ _ _
      _ ≤ Z (X m.1) * X i.1 + Z (X m.1) * X (i.1 + 1) := Nat.add_le_add (hcross i.1) (hcross (i.1 + 1))
      _ = Z (X m.1) * (X i.1 + X (i.1 + 1)) := (Nat.mul_add _ _ _).symm
  have hcancel : d i * X m.1 ≤ X i.1 + X (i.1 + 1) := by
    have : Z (X m.1) * (d i * X m.1) ≤ Z (X m.1) * (X i.1 + X (i.1 + 1)) := by
      linarith
    exact Nat.le_of_mul_le_mul_left this hZm_pos
  have hrec : d i * X m.1 = d i ^ 2 + X i.1 + X (i.1 + 1) := by
    rw [← hi2]
    exact smallFactor_rec (X i.1) (X (i.1 + 1))
  have hd_sq : 1 ≤ d i ^ 2 := by
    have := hd_pos i
    nlinarith
  omega

/-- Finite bounded-height exclusion of peak-aligned odd cycles of period `3 ≤ p ≤ 13`. -/
def H1 : Prop := ∀ a b p : ℕ, Odd a → Odd b → 13 ≤ a → 13 ≤ b → a.gcd b = 1 →
  3 ≤ p → p ≤ 13 → 3 ≤ b.gcd (1 + a + b) →
  (∀ k, term a b k ≤ 1 + a + b) → 1 + a + b ≤ 256 ^ (3 * 2 ^ p) →
  st a b p ≠ (a, b)

/-- Exclusion of peak-aligned odd cycles of period `14 ≤ p` within the a priori height bound. -/
def H2 : Prop := ∀ a b p : ℕ, Odd a → Odd b → 13 ≤ a → 13 ≤ b → a.gcd b = 1 →
  14 ≤ p → 3 ≤ b.gcd (1 + a + b) →
  (∀ k, term a b k ≤ 1 + a + b) → 1 + a + b ≤ 256 ^ (3 * 2 ^ p) →
  st a b p ≠ (a, b)

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H1_R1.H2 := by
  intro h₁ h₂ x y _ _ hx hy i j _ hsame
  by_contra hne
  let lo := min i j
  let p := max i j - lo
  have hp : 0 < p := by dsimp [p, lo]; omega
  have he : st x y (lo + p) = st x y lo := by
    have hmax : lo + p = max i j := by dsimp [p, lo]; omega
    rw [hmax]
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, show lo = i from min_eq_left hij, hsame]
    · rw [max_eq_left hji, show lo = j from min_eq_right hji, hsame]
  let a := (st x y lo).1
  let b := (st x y lo).2
  obtain ⟨ha, hb⟩ := odd_states hx hy lo
  have hcyc : st a b p = (a, b) := by
    rw [state_shift] at he
    exact he.trans (Prod.eta _).symm
  obtain ⟨a', b', ha', hb', ha13, hb13, hcop, hp3, hgcd_next, hpeak_all, hcyc'⟩ :=
    odd_cycle_peak_rotation hp ha hb hcyc
  have hpeak_val : term a' b' 2 = 1 + a' + b' := by
    change a'.gcd b' + (a' + b') / a'.gcd b' = 1 + a' + b'
    rw [hcop, Nat.div_one]
    omega
  have hbound : 1 + a' + b' ≤ 256 ^ (3 * 2 ^ p) := by
    rw [← hpeak_val]
    exact cycle_peak_bound hp ha'.pos hb'.pos hcyc' 2
  by_cases hp13 : p ≤ 13
  · exact h₁ a' b' p ha' hb' ha13 hb13 hcop hp3 hp13 hgcd_next hpeak_all hbound hcyc'
  · exact h₂ a' b' p ha' hb' ha13 hb13 hcop (by omega) hgcd_next hpeak_all hbound hcyc'

/-- Exact converse: `OMA.R_oeis_a351871_R1_H1_R1.H2` implies both `H1` and `H2`. -/
theorem exact_split (h : OMA.R_oeis_a351871_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro a b p ha hb ha13 hb13 hcop hp3 _ _ _ _ hcyc
    have h0 := h a b (by omega) (by omega) ha hb 0 p hcop (by simpa [st] using hcyc.symm)
    omega
  · intro a b p ha hb ha13 hb13 hcop hp14 _ _ _ hcyc
    have h0 := h a b (by omega) (by omega) ha hb 0 p hcop (by simpa [st] using hcyc.symm)
    omega

end OMA.R_oeis_a351871_R1_H1_R1_H2_R2
