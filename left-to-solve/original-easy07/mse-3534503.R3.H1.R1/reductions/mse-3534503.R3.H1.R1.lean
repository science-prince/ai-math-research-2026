import OMAReductions.R_mse_3534503_R3
import Mathlib

/-!
Unconditional elimination of one-prime odd squares and a large infinite family of two-prime
odd squares for the residual mixed-index branch `mse-3534503.R3.H1`.

1. Any odd prime power `b = p^a` satisfies `σ₁(b²) ≡ 1 (mod p)` and `σ₁(b²) > 1`, so `σ₁(b²)`
   can never divide `(b²)^m`.
2. For any two-prime odd base `b = p^a q^c` (`p ≠ q` odd primes), the local divisor sum
   `S_q = ∑_{i=0}^{2c} q^i` divides `σ₁(b²) ∣ b^{2m}` and is coprime to `q`, forcing `S_q = p^t`
   with `t ≥ 1`. If `p ∣ q - 1`, Lifting the Exponent (`padicValNat.pow_sub_pow`) forces
   `t = v_p(2c + 1)`, hence `S_q = p^t ≤ 2c + 1`, contradicting `S_q > 2c + 1`.
3. Consequently, `p ∣ S_q` forces `ord_p(q)` to be an odd divisor `≥ 3` of both `p - 1` and
   `2c + 1`, and symmetrically for `ord_q(p)`. In particular, neither `p` nor `q` can be a
   Fermat prime (such as `3` or `5`), giving `7 ≤ p < q`.

This splits `mse-3534503.R3.H1` into two strictly narrower residual branches:
- `H1`: two-prime odd bases with `7 ≤ p < q`, `¬ p ∣ q - 1`, `¬ q ∣ p - 1`, and odd
  multiplicative orders `≥ 3` dividing the respective local geometric-sum lengths.
- `H2`: odd bases with at least three distinct prime factors.
-/

namespace OMA.R_mse_3534503_R3_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma local_geom_sum_dvd {b p : ℕ} (hp : p ∈ b.primeFactors) :
    (∑ i ∈ range (2 * b.factorization p + 1), p ^ i) ∣ σ 1 (b ^ 2) := by
  have hb0 : b ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hb0),
    Nat.primeFactors_pow b (by decide : 2 ≠ 0)]
  simp only [mul_one]
  have hmem := Finset.dvd_prod_of_mem
    (fun q : ℕ => ∑ i ∈ range ((b ^ 2).factorization q + 1), q ^ i) hp
  rw [Nat.factorization_pow] at hmem ⊢
  simpa [Finsupp.smul_apply, nsmul_eq_mul] using hmem

private lemma not_dvd_geom_sum_self {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) :
    ¬ p ∣ ∑ i ∈ range L, p ^ i := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have h0 : ((∑ i ∈ range L, p ^ i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hd
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h0
  push_cast at h0
  have hsum : ∑ x ∈ range L', (p : ZMod p) ^ (x + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero x)]
  rw [hsum, zero_add, pow_zero] at h0
  exact one_ne_zero h0

private lemma geom_sum_gt_length {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    L < ∑ i ∈ range L, q ^ i := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hge : L' ≤ ∑ x ∈ range L', q ^ (x + 1 + 1) := by
    calc L' = ∑ _x ∈ range L', 1 := by simp
      _ ≤ ∑ x ∈ range L', q ^ (x + 1 + 1) := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.one_le_pow _ _ (by omega)
  simp only [pow_zero, zero_add, pow_one]
  omega

private lemma one_prime_impossible {b m p : ℕ} (hb : b.primeFactors = {p}) :
    ¬ σ 1 (b ^ 2) ∣ (b ^ 2) ^ m := by
  intro hd
  have hp_mem : p ∈ b.primeFactors := by rw [hb]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hb0 : b ≠ 0 := (Nat.mem_primeFactors.mp hp_mem).2.2
  have hfac : 1 ≤ b.factorization p := by
    have := Nat.Prime.dvd_iff_one_le_factorization hp hb0
    exact this.mp (Nat.mem_primeFactors.mp hp_mem).2.1
  set S := ∑ i ∈ range (2 * b.factorization p + 1), p ^ i
  have hS_gt : 1 < S := by
    have := geom_sum_gt_length hp.two_le (by omega : 2 ≤ 2 * b.factorization p + 1)
    omega
  have hS_dvd : S ∣ (b ^ 2) ^ m := (local_geom_sum_dvd hp_mem).trans hd
  obtain ⟨r, hr, hrS⟩ := Nat.exists_prime_and_dvd (by omega : S ≠ 1)
  have hr_b : r ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow (hrS.trans hS_dvd)), hb0⟩
  rw [hb, Finset.mem_singleton] at hr_b
  rw [hr_b] at hrS
  exact not_dvd_geom_sum_self hp (by omega) hrS

private lemma two_prime_geom_sum_eq_pow {b m p q : ℕ}
    (hb : b.primeFactors = {p, q}) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) :
    let S := ∑ i ∈ range (2 * b.factorization q + 1), q ^ i
    1 < S ∧ S = p ^ (padicValNat p S) ∧ p ∣ S := by
  have hq_mem : q ∈ b.primeFactors := by rw [hb]; simp
  have hb0 : b ≠ 0 := (Nat.mem_primeFactors.mp hq_mem).2.2
  have hfac : 1 ≤ b.factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hq hb0).mp (Nat.mem_primeFactors.mp hq_mem).2.1
  set S := ∑ i ∈ range (2 * b.factorization q + 1), q ^ i
  have hS_gt : 1 < S := by
    have := geom_sum_gt_length hq.two_le (by omega : 2 ≤ 2 * b.factorization q + 1)
    omega
  have hS_ne0 : S ≠ 0 := by omega
  have hS_dvd : S ∣ (b ^ 2) ^ m := (local_geom_sum_dvd hq_mem).trans hd
  have hsub : S.primeFactors ⊆ {p} := by
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrb : r ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrp, hrp.dvd_of_dvd_pow (hrp.dvd_of_dvd_pow (hrd.trans hS_dvd)), hb0⟩
    rw [hb, Finset.mem_insert, Finset.mem_singleton] at hrb
    rcases hrb with rfl | rfl
    · exact Finset.mem_singleton_self r
    · exact absurd hrd (not_dvd_geom_sum_self hq (by omega))
  have hne : S.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hS_gt
  have hpf : S.primeFactors = {p} := by
    ext r
    constructor
    · exact fun hr => hsub hr
    · intro hr
      rw [Finset.mem_singleton] at hr
      obtain ⟨r0, hr0⟩ := hne
      have := Finset.mem_singleton.mp (hsub hr0)
      rw [hr, ← this]
      exact hr0
  have hpS : p ∣ S := (Nat.mem_primeFactors.mp (by rw [hpf]; simp)).2.1
  have hpow : S = p ^ (padicValNat p S) := by
    have hprod := Nat.prod_factorization_pow_eq_self hS_ne0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hprod
    rw [Nat.factorization_def S hp] at hprod
    exact hprod.symm
  exact ⟨hS_gt, hpow, hpS⟩

private lemma two_prime_not_dvd_sub_one {b m p q : ℕ}
    (hb : b.primeFactors = {p, q}) (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hpq : p ≠ q) (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) :
    ¬ p ∣ q - 1 := by
  intro hpq1
  have hq_mem : q ∈ b.primeFactors := by rw [hb]; simp
  have hb0 : b ≠ 0 := (Nat.mem_primeFactors.mp hq_mem).2.2
  have hfac : 1 ≤ b.factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hq hb0).mp (Nat.mem_primeFactors.mp hq_mem).2.1
  set L := 2 * b.factorization q + 1
  set S := ∑ i ∈ range L, q ^ i
  obtain ⟨hS_gt, hS_pow, _⟩ := two_prime_geom_sum_eq_pow hb hp hq hpq hd
  have hgeom : q ^ L - 1 = S * (q - 1) := by
    have h := geom_sum_mul (q : ℤ) L
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqL1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ hq.pos
    zify [hqL1, hq1]
    simpa only [S, Nat.cast_sum, Nat.cast_pow] using h.symm
  have hnd : ¬ p ∣ q := by
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  let _ : Fact p.Prime := ⟨hp⟩
  have hS_gt' : 1 < S := by simpa only [S, L] using hS_gt
  have hS_pow' : S = p ^ padicValNat p S := by simpa only [S, L] using hS_pow
  have hlte := padicValNat.pow_sub_pow (p := p) (hp.odd_of_ne_two (by omega))
    (x := q) (y := 1) hq.one_lt hpq1 hnd (n := L) (by omega)
  rw [one_pow, hgeom, padicValNat.mul (by omega : S ≠ 0) (by have := hq.two_le; omega)] at hlte
  have hval : padicValNat p S = padicValNat p L := by omega
  have hdvdL : S ∣ L := by
    rw [hS_pow', hval]
    exact pow_padicValNat_dvd
  have hle : S ≤ L := Nat.le_of_dvd (by omega) hdvdL
  have hlt : L < S := geom_sum_gt_length hq.two_le (by omega)
  omega

private lemma two_prime_order_props {b m p q : ℕ}
    (hb : b.primeFactors = {p, q}) (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hpq : p ≠ q) (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) :
    3 ≤ orderOf (q : ZMod p) ∧ Odd (orderOf (q : ZMod p)) ∧
    orderOf (q : ZMod p) ∣ 2 * b.factorization q + 1 ∧ 7 ≤ p := by
  let _ : Fact p.Prime := ⟨hp⟩
  set L := 2 * b.factorization q + 1
  set S := ∑ i ∈ range L, q ^ i
  obtain ⟨_, _, hpS⟩ := two_prime_geom_sum_eq_pow hb hp hq hpq hd
  have hS0 : ((S : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
  have hpow : (q : ZMod p) ^ L = 1 := by
    have h := geom_sum_mul (q : ZMod p) L
    have hS0' : ∑ i ∈ range L, (q : ZMod p) ^ i = 0 := by
      simpa only [S, Nat.cast_sum, Nat.cast_pow] using hS0
    rw [hS0', zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hord_dvd : orderOf (q : ZMod p) ∣ L := orderOf_dvd_of_pow_eq_one hpow
  have hL_odd : Odd L := ⟨b.factorization q, by omega⟩
  have hord_odd : Odd (orderOf (q : ZMod p)) := hL_odd.of_dvd_nat hord_dvd
  have hord_ne0 : orderOf (q : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hord_dvd; omega
  have hord_ne1 : orderOf (q : ZMod p) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have hsub : ((q - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hq.one_lt.le, h1]; simp
    exact two_prime_not_dvd_sub_one hb hp hp2 hq hpq hd ((ZMod.natCast_eq_zero_iff _ p).mp hsub)
  have hord_ge3 : 3 ≤ orderOf (q : ZMod p) := by
    obtain ⟨t, ht⟩ := hord_odd
    omega
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : L ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hord_p1 : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hq0
  have hp_ge7 : 7 ≤ p := by
    by_contra! hlt
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hcases : p = 3 ∨ p = 5 := by obtain ⟨t, ht⟩ := hp_odd; omega
    rcases hcases with rfl | rfl
    · have := Nat.le_of_dvd (by omega) hord_p1; omega
    · obtain ⟨t, ht⟩ := hord_odd
      have := Nat.le_of_dvd (by omega) hord_p1
      have h4 : orderOf (q : ZMod 5) = 3 := by omega
      rw [h4] at hord_p1
      norm_num at hord_p1
  exact ⟨hord_ge3, hord_odd, hord_dvd, hp_ge7⟩

/-- Residual two-prime odd squares after eliminating `p ∣ q - 1`, `q ∣ p - 1`, and all
Fermat primes (including `p = 3` and `p = 5`). -/
def H1 : Prop :=
  ∀ k m p q : ℕ, 1 ≤ k →
    (2 * k + 1).primeFactors = {p, q} →
    p.Prime → q.Prime → 7 ≤ p → p < q →
    ¬ p ∣ q - 1 → ¬ q ∣ p - 1 →
    3 ≤ orderOf (q : ZMod p) → Odd (orderOf (q : ZMod p)) →
    orderOf (q : ZMod p) ∣ 2 * (2 * k + 1).factorization q + 1 →
    3 ≤ orderOf (p : ZMod q) → Odd (orderOf (p : ZMod q)) →
    orderOf (p : ZMod q) ∣ 2 * (2 * k + 1).factorization p + 1 →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

/-- Residual odd squares with at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 3 ≤ (2 * k + 1).primeFactors.card →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

theorem main : H1 → H2 → OMA.R_mse_3534503_R3.H1 := by
  intro h1 h2 k hk _hnc m hd
  set b := 2 * k + 1 with hbdef
  have hb1 : 1 < b := by omega
  have hcard_pos : 0 < b.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hb1)
  by_cases hc1 : b.primeFactors.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    exact one_prime_impossible hp hd
  · by_cases hc2 : b.primeFactors.card = 2
    · obtain ⟨a, c, hac, hpair⟩ := Finset.card_eq_two.mp hc2
      have hpa : a.Prime := (Nat.mem_primeFactors.mp (by rw [hpair]; simp)).1
      have hpc : c.Prime := (Nat.mem_primeFactors.mp (by rw [hpair]; simp)).1
      have hodd : Odd b := ⟨k, by omega⟩
      have ha_gt2 : 2 < a := by
        have hda : a ∣ b := (Nat.mem_primeFactors.mp (by rw [hpair]; simp)).2.1
        have := hpa.two_le
        by_contra! hle
        have : a = 2 := by omega
        rw [this] at hda
        obtain ⟨t, ht⟩ := hodd; omega
      have hc_gt2 : 2 < c := by
        have hdc : c ∣ b := (Nat.mem_primeFactors.mp (by rw [hpair]; simp)).2.1
        have := hpc.two_le
        by_contra! hle
        have : c = 2 := by omega
        rw [this] at hdc
        obtain ⟨t, ht⟩ := hodd; omega
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · have hpair' : b.primeFactors = {c, a} := by rw [hpair, Finset.pair_comm]
        have hnd1 := two_prime_not_dvd_sub_one hpair hpa ha_gt2 hpc hac hd
        have hnd2 := two_prime_not_dvd_sub_one hpair' hpc hc_gt2 hpa hac.symm hd
        obtain ⟨ho1, hodd1, hdvd1, hge7⟩ := two_prime_order_props hpair hpa ha_gt2 hpc hac hd
        obtain ⟨ho2, hodd2, hdvd2, _⟩ := two_prime_order_props hpair' hpc hc_gt2 hpa hac.symm hd
        exact h1 k m a c hk hpair hpa hpc hge7 hlt hnd1 hnd2 ho1 hodd1 hdvd1 ho2 hodd2 hdvd2 hd
      · have hpair' : b.primeFactors = {c, a} := by rw [hpair, Finset.pair_comm]
        have hnd1 := two_prime_not_dvd_sub_one hpair' hpc hc_gt2 hpa hac.symm hd
        have hnd2 := two_prime_not_dvd_sub_one hpair hpa ha_gt2 hpc hac hd
        obtain ⟨ho1, hodd1, hdvd1, hge7⟩ := two_prime_order_props hpair' hpc hc_gt2 hpa hac.symm hd
        obtain ⟨ho2, hodd2, hdvd2, _⟩ := two_prime_order_props hpair hpa ha_gt2 hpc hac hd
        exact h1 k m c a hk hpair' hpc hpa hge7 hlt hnd1 hnd2 ho1 hodd1 hdvd1 ho2 hodd2 hdvd2 hd
    · exact h2 k m hk (by change 3 ≤ b.primeFactors.card; omega) hd

end OMA.R_mse_3534503_R3_H1_R1
