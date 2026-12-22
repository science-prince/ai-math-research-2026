import OMAReductions.R_mo_342609_R2

/-!
# Reduction of `mo-342609.R2.H1`: 2-adic Euler form, golden-ratio bound, `a = 0` elimination for `ω(u) ≤ 5`, and `ω(u) = 3` collapse

For an odd integer `u` with `3 ≤ u.primeFactors.card` and `a : ℕ` satisfying
`(2^(a+1) - 1) * sigma 1 u + 2 = 2^(a+1) * (u + u.totient)`, we prove:
1. Universal golden-ratio totient bound: `u.totient * u.totient + u * u.totient < u * u`.
2. Complete elimination of `a = 0` whenever `u.primeFactors.card ≤ 5` (forcing `6 ≤ u.primeFactors.card`).
3. Exact 2-adic dichotomy: either `a = 0` (with `4 ∣ sigma 1 u` and `6 ≤ ω(u)`), or `1 ≤ a` with
   `sigma 1 u % 4 = 2`, which forces the Euler-type prime factorization
   `∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧ ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q)`.
4. Universal gcd obstruction: `Nat.Coprime (Nat.gcd u u.totient) (2^(a+1) - 1)`.
5. Complete `ω(u) = 3` structural collapse: `3 ∣ u` is forced by the golden-ratio bound, hence `9 ∣ u`,
   `3 ∣ Nat.gcd u u.totient`, and therefore `Even a` and `2 ≤ a`.
-/

namespace OMA.R_mo_342609_R2_H1_R1

open ArithmeticFunction Finset

private lemma finset_prod_lt_prod_of_nonempty {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) (hs : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (mem_insert_self a t)
    have hlta : f a < g a := hlt a (mem_insert_self a t)
    by_cases ht : t.Nonempty
    · have hih := ih
        (fun i hi => hf i (mem_insert_of_mem hi))
        (fun i hi => hlt i (mem_insert_of_mem hi)) ht
      exact Nat.mul_lt_mul_of_lt_of_lt hlta hih
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, Finset.prod_empty,
          mul_one, mul_one]
      exact hlta

private lemma sigma_prod_primeFactors {u : ℕ} (hu : u ≠ 0) :
    sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
  have hprod_u : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u :=
    (Nat.prod_primeFactors_pow_factorization hu).symm
  conv_lhs => rw [← hprod_u]
  have hcop : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      sigma 1 (∏ p ∈ s, p ^ u.factorization p) = ∏ p ∈ s, sigma 1 (p ^ u.factorization p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [isMultiplicative_sigma.map_one]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_prime : a.Prime := hs a (mem_insert_self a t)
      have hcop_at : Nat.Coprime (a ^ u.factorization a) (∏ p ∈ t, p ^ u.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime : p.Prime := hs p (mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes ha_prime hp_prime).mpr hne).pow _ _
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop_at,
          ih (fun p hp => hs p (mem_insert_of_mem hp))]
  exact hcop u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma totient_prod_primeFactors {u : ℕ} (hu : u ≠ 0) :
    u.totient = ∏ p ∈ u.primeFactors, (p ^ u.factorization p).totient := by
  have hprod_u : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u :=
    (Nat.prod_primeFactors_pow_factorization hu).symm
  conv_lhs => rw [← hprod_u]
  have hcop : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p ^ u.factorization p).totient = ∏ p ∈ s, (p ^ u.factorization p).totient := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_prime : a.Prime := hs a (mem_insert_self a t)
      have hcop_at : Nat.Coprime (a ^ u.factorization a) (∏ p ∈ t, p ^ u.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime : p.Prime := hs p (mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes ha_prime hp_prime).mpr hne).pow _ _
      rw [Nat.totient_mul hcop_at, ih (fun p hp => hs p (mem_insert_of_mem hp))]
  exact hcop u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma prime_pow_sigma_mul_totient_lt {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sigma 1 (p ^ e) * (p ^ e).totient < p ^ e * p ^ e := by
  rw [sigma_one_apply_prime_pow hp, Nat.totient_prime_pow hp he]
  have hgeom : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    have h1 := geom_sum_mul_add (p - 1) (e + 1)
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    rw [hp1] at h1
    omega
  have hlt : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) < p ^ (e + 1) := by omega
  have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hmul := Nat.mul_lt_mul_of_pos_right hlt hpos
  have hexp : p ^ (e + 1) * p ^ (e - 1) = p ^ e * p ^ e := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    (∑ i ∈ range (e + 1), p ^ i) * (p ^ (e - 1) * (p - 1))
        = (∑ i ∈ range (e + 1), p ^ i) * (p - 1) * p ^ (e - 1) := by ring
    _ < p ^ (e + 1) * p ^ (e - 1) := hmul
    _ = p ^ e * p ^ e := hexp

private lemma sigma_mul_totient_lt {u : ℕ} (hu : 1 < u) :
    sigma 1 u * u.totient < u * u := by
  have hu0 : u ≠ 0 := by omega
  have hpf_ne : u.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hu0⟩⟩
  have hprod_u : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u :=
    (Nat.prod_primeFactors_pow_factorization hu0).symm
  rw [sigma_prod_primeFactors hu0, totient_prod_primeFactors hu0, ← Finset.prod_mul_distrib]
  have hprod_sq : u * u = ∏ p ∈ u.primeFactors, (p ^ u.factorization p * p ^ u.factorization p) := by
    rw [Finset.prod_mul_distrib, hprod_u]
  rw [hprod_sq]
  apply finset_prod_lt_prod_of_nonempty u.primeFactors
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mul_pos
      (by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp_prime.ne_zero)⟩)
      (Nat.totient_pos.mpr (pow_pos hp_prime.pos _))
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have he : 0 < u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact prime_pow_sigma_mul_totient_lt hp_prime he
  · exact hpf_ne

private lemma sigma_gt_add_totient {u a : ℕ} (hu : 1 < u)
    (eqn : (2 ^ (a + 1) - 1) * sigma 1 u + 2 = 2 ^ (a + 1) * (u + u.totient)) :
    u + u.totient < sigma 1 u := by
  have hsig_ge : 1 + u ≤ sigma 1 u := by
    rw [sigma_one_apply]
    have h1 : 1 ∈ u.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hu_mem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_refl u, by omega⟩
    have hsub : ({1, u} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ u)] at hsum
    exact hsum
  have hpow : 2 ≤ 2 ^ (a + 1) := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    rw [pow_succ]
    omega
  by_contra hle
  push Not at hle
  have hmul : 2 ^ (a + 1) * sigma 1 u ≤ 2 ^ (a + 1) * (u + u.totient) := Nat.mul_le_mul_left _ hle
  have h1 : 1 ≤ 2 ^ (a + 1) := by omega
  zify [h1] at eqn
  zify at hsig_ge hpow hle hmul
  nlinarith

private lemma golden_ratio_bound {u a : ℕ} (hu : 1 < u)
    (eqn : (2 ^ (a + 1) - 1) * sigma 1 u + 2 = 2 ^ (a + 1) * (u + u.totient)) :
    u.totient * u.totient + u * u.totient < u * u := by
  have hgt := sigma_gt_add_totient hu eqn
  have hlt := sigma_mul_totient_lt hu
  have htot_pos : 0 < u.totient := Nat.totient_pos.mpr (by omega)
  have hmul : (u + u.totient) * u.totient < sigma 1 u * u.totient :=
    Nat.mul_lt_mul_of_pos_right hgt htot_pos
  nlinarith

private lemma totient_prod_eq (u : ℕ) (hu : u ≠ 0) :
    u.totient * ∏ p ∈ u.primeFactors, p = u * ∏ p ∈ u.primeFactors, (p - 1) := by
  have hprod_u : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u :=
    (Nat.prod_primeFactors_pow_factorization hu).symm
  rw [totient_prod_primeFactors hu, ← Finset.prod_mul_distrib]
  conv_rhs => arg 1; rw [← hprod_u]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [Nat.totient_prime_pow hp_prime he]
  have hpow : p ^ (u.factorization p - 1) * p = p ^ u.factorization p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  calc
    p ^ (u.factorization p - 1) * (p - 1) * p
        = (p ^ (u.factorization p - 1) * p) * (p - 1) := by ring
    _ = p ^ u.factorization p * (p - 1) := by rw [hpow]

private lemma odd_prime_next_ge {p q : ℕ} (hq : q.Prime) (hpq : p < q) :
    (p = 3 → 5 ≤ q) ∧ (p = 5 → 7 ≤ q) ∧ (p = 7 → 11 ≤ q) ∧ (p = 11 → 13 ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    by_contra h
    have : q = 4 := by omega
    subst this; exact absurd hq (by decide)
  · rintro rfl
    by_contra h
    have : q = 6 := by omega
    subst this; exact absurd hq (by decide)
  · rintro rfl
    by_contra h
    have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · rintro rfl
    by_contra h
    have : q = 12 := by omega
    subst this; exact absurd hq (by decide)

private lemma mul_ratio_mono {a b : ℕ} (hab : a ≤ b) : (a - 1) * b ≤ a * (b - 1) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.add_sub_cancel]
      nlinarith

private lemma odd_primes_list_bound_5 (L : List ℕ)
    (hsorted : L.Pairwise (· < ·))
    (hprimes : ∀ p ∈ L, p.Prime ∧ Odd p)
    (hlen : L.length ≤ 5) :
    5760 * L.prod ≤ 15015 * (L.map (· - 1)).prod := by
  match L with
  | [] => simp
  | [p₁] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have ⟨hp1, ho1⟩ := hprimes p₁ (by simp)
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have m1 := mul_ratio_mono hge1
    nlinarith
  | [p₁, p₂] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have ⟨hp1, ho1⟩ := hprimes p₁ (by simp)
    have ⟨hp2, ho2⟩ := hprimes p₂ (by simp)
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have hge2 : 5 ≤ p₂ := by
      by_cases h3 : p₁ = 3
      · exact (odd_prime_next_ge hp2 (h3 ▸ h12)).1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have m1 := mul_ratio_mono hge1
    have m2 := mul_ratio_mono hge2
    have hmul := Nat.mul_le_mul m1 m2
    nlinarith
  | [p₁, p₂, p₃] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
    have ⟨hp1, ho1⟩ := hprimes p₁ (by simp)
    have ⟨hp2, ho2⟩ := hprimes p₂ (by simp)
    have ⟨hp3, ho3⟩ := hprimes p₃ (by simp)
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have hge2 : 5 ≤ p₂ := by
      by_cases h3 : p₁ = 3
      · exact (odd_prime_next_ge hp2 (h3 ▸ h12)).1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have hge3 : 7 ≤ p₃ := by
      by_cases h5 : p₂ = 5
      · exact (odd_prime_next_ge hp3 (h5 ▸ h23)).2.1 rfl
      · have := Nat.odd_iff.mp ho2; omega
    have m1 := mul_ratio_mono hge1
    have m2 := mul_ratio_mono hge2
    have m3 := mul_ratio_mono hge3
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3
    have hmul' : 48 * (p₁ * (p₂ * p₃)) ≤ 105 * ((p₁ - 1) * ((p₂ - 1) * (p₃ - 1))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    omega
  | [p₁, p₂, p₃, p₄] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have hs2 := (List.pairwise_cons.mp hsorted).2
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp hs2).1 p₃ (by simp)
    have hs3 := (List.pairwise_cons.mp hs2).2
    have h34 : p₃ < p₄ := (List.pairwise_cons.mp hs3).1 p₄ (by simp)
    have ⟨hp1, ho1⟩ := hprimes p₁ (by simp)
    have ⟨hp2, ho2⟩ := hprimes p₂ (by simp)
    have ⟨hp3, ho3⟩ := hprimes p₃ (by simp)
    have ⟨hp4, ho4⟩ := hprimes p₄ (by simp)
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have hge2 : 5 ≤ p₂ := by
      by_cases h3 : p₁ = 3
      · exact (odd_prime_next_ge hp2 (h3 ▸ h12)).1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have hge3 : 7 ≤ p₃ := by
      by_cases h5 : p₂ = 5
      · exact (odd_prime_next_ge hp3 (h5 ▸ h23)).2.1 rfl
      · have := Nat.odd_iff.mp ho2; omega
    have hge4 : 11 ≤ p₄ := by
      by_cases h7 : p₃ = 7
      · exact (odd_prime_next_ge hp4 (h7 ▸ h34)).2.2.1 rfl
      · have := Nat.odd_iff.mp ho3
        have hne9 : p₃ ≠ 9 := by intro h; subst h; exact absurd hp3 (by decide)
        omega
    have m1 := mul_ratio_mono hge1
    have m2 := mul_ratio_mono hge2
    have m3 := mul_ratio_mono hge3
    have m4 := mul_ratio_mono hge4
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3) m4
    have hmul' : 480 * (p₁ * (p₂ * (p₃ * p₄))) ≤ 1155 * ((p₁ - 1) * ((p₂ - 1) * ((p₃ - 1) * (p₄ - 1)))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    omega
  | [p₁, p₂, p₃, p₄, p₅] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have hs2 := (List.pairwise_cons.mp hsorted).2
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp hs2).1 p₃ (by simp)
    have hs3 := (List.pairwise_cons.mp hs2).2
    have h34 : p₃ < p₄ := (List.pairwise_cons.mp hs3).1 p₄ (by simp)
    have hs4 := (List.pairwise_cons.mp hs3).2
    have h45 : p₄ < p₅ := (List.pairwise_cons.mp hs4).1 p₅ (by simp)
    have ⟨hp1, ho1⟩ := hprimes p₁ (by simp)
    have ⟨hp2, ho2⟩ := hprimes p₂ (by simp)
    have ⟨hp3, ho3⟩ := hprimes p₃ (by simp)
    have ⟨hp4, ho4⟩ := hprimes p₄ (by simp)
    have ⟨hp5, ho5⟩ := hprimes p₅ (by simp)
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have hge2 : 5 ≤ p₂ := by
      by_cases h3 : p₁ = 3
      · exact (odd_prime_next_ge hp2 (h3 ▸ h12)).1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have hge3 : 7 ≤ p₃ := by
      by_cases h5 : p₂ = 5
      · exact (odd_prime_next_ge hp3 (h5 ▸ h23)).2.1 rfl
      · have := Nat.odd_iff.mp ho2; omega
    have hge4 : 11 ≤ p₄ := by
      by_cases h7 : p₃ = 7
      · exact (odd_prime_next_ge hp4 (h7 ▸ h34)).2.2.1 rfl
      · have := Nat.odd_iff.mp ho3
        have hne9 : p₃ ≠ 9 := by intro h; subst h; exact absurd hp3 (by decide)
        omega
    have hge5 : 13 ≤ p₅ := by
      by_cases h11 : p₄ = 11
      · exact (odd_prime_next_ge hp5 (h11 ▸ h45)).2.2.2 rfl
      · have := Nat.odd_iff.mp ho4; omega
    have m1 := mul_ratio_mono hge1
    have m2 := mul_ratio_mono hge2
    have m3 := mul_ratio_mono hge3
    have m4 := mul_ratio_mono hge4
    have m5 := mul_ratio_mono hge5
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3) m4) m5
    have hmul' : 5760 * (p₁ * (p₂ * (p₃ * (p₄ * p₅)))) ≤ 15015 * ((p₁ - 1) * ((p₂ - 1) * ((p₃ - 1) * ((p₄ - 1) * (p₅ - 1))))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

private lemma odd_primes_list_bound_3_ge5 (L : List ℕ)
    (hsorted : L.Pairwise (· < ·))
    (hprimes : ∀ p ∈ L, p.Prime ∧ Odd p ∧ 5 ≤ p)
    (hlen : L.length = 3) :
    240 * L.prod ≤ 385 * (L.map (· - 1)).prod := by
  match L with
  | [p₁, p₂, p₃] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
    have ⟨hp1, ho1, hge1⟩ := hprimes p₁ (by simp)
    have ⟨hp2, ho2, _⟩ := hprimes p₂ (by simp)
    have ⟨hp3, ho3, _⟩ := hprimes p₃ (by simp)
    have hge2 : 7 ≤ p₂ := by
      by_cases h5 : p₁ = 5
      · exact (odd_prime_next_ge hp2 (h5 ▸ h12)).2.1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have hge3 : 11 ≤ p₃ := by
      by_cases h7 : p₂ = 7
      · exact (odd_prime_next_ge hp3 (h7 ▸ h23)).2.2.1 rfl
      · have := Nat.odd_iff.mp ho2
        have hne9 : p₂ ≠ 9 := by intro h; subst h; exact absurd hp2 (by decide)
        omega
    have m1 := mul_ratio_mono hge1
    have m2 := mul_ratio_mono hge2
    have m3 := mul_ratio_mono hge3
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3
    have hmul' : 240 * (p₁ * (p₂ * p₃)) ≤ 385 * ((p₁ - 1) * ((p₂ - 1) * (p₃ - 1))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma finset_sort_pairwise_lt (S : Finset ℕ) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hnd := Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

private lemma finset_sort_prod_eq (S : Finset ℕ) :
    (S.sort (· ≤ ·)).prod = ∏ p ∈ S, p := by
  have hms : ((S.sort (· ≤ ·)) : Multiset ℕ) = S.val := Finset.sort_eq S (· ≤ ·)
  rw [← Multiset.prod_coe, hms, Finset.prod_eq_multiset_prod, Multiset.map_id']

private lemma finset_sort_map_prod_eq (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.sort (· ≤ ·)).map f).prod = ∏ p ∈ S, f p := by
  have hms : ((S.sort (· ≤ ·)) : Multiset ℕ) = S.val := Finset.sort_eq S (· ≤ ·)
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hms, Finset.prod_eq_multiset_prod]

private lemma prod_primeFactors_pos (u : ℕ) : 0 < ∏ p ∈ u.primeFactors, p :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma odd_prime_of_mem_primeFactors {u p : ℕ} (hu : Odd u) (hp : p ∈ u.primeFactors) :
    p.Prime ∧ Odd p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  refine ⟨hpr, ?_⟩
  by_contra hnot
  have h2 : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (dvd_trans h2 hdvd))

private lemma totient_lower_bound_le_five {u : ℕ} (hu : Odd u) (hcard : u.primeFactors.card ≤ 5) :
    384 * u ≤ 1001 * u.totient := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let L := u.primeFactors.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt u.primeFactors
  have hprimes : ∀ p ∈ L, p.Prime ∧ Odd p := fun p hp =>
    odd_prime_of_mem_primeFactors hu ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hlen : L.length ≤ 5 := by simpa [L] using hcard
  have hbound := odd_primes_list_bound_5 L hsorted hprimes hlen
  rw [finset_sort_prod_eq u.primeFactors, finset_sort_map_prod_eq u.primeFactors (· - 1)] at hbound
  have heq := totient_prod_eq u hu0
  have hpos := prod_primeFactors_pos u
  have hmul : (5760 * u) * (∏ p ∈ u.primeFactors, p) ≤ (15015 * u.totient) * (∏ p ∈ u.primeFactors, p) := by
    calc
      (5760 * u) * (∏ p ∈ u.primeFactors, p) = u * (5760 * ∏ p ∈ u.primeFactors, p) := by ring
      _ ≤ u * (15015 * ∏ p ∈ u.primeFactors, (p - 1)) := Nat.mul_le_mul_left u hbound
      _ = 15015 * (u * ∏ p ∈ u.primeFactors, (p - 1)) := by ring
      _ = 15015 * (u.totient * ∏ p ∈ u.primeFactors, p) := by rw [← heq]
      _ = (15015 * u.totient) * (∏ p ∈ u.primeFactors, p) := by ring
  have hcancel : 5760 * u ≤ 15015 * u.totient := Nat.le_of_mul_le_mul_right hmul hpos
  omega

private lemma totient_lower_bound_three_no3 {u : ℕ} (hu : Odd u)
    (hcard : u.primeFactors.card = 3) (hno3 : 3 ∉ u.primeFactors) :
    48 * u ≤ 77 * u.totient := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let L := u.primeFactors.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt u.primeFactors
  have hprimes : ∀ p ∈ L, p.Prime ∧ Odd p ∧ 5 ≤ p := by
    intro p hp
    have hmem := (Finset.mem_sort (· ≤ ·)).mp hp
    have ⟨hpr, ho⟩ := odd_prime_of_mem_primeFactors hu hmem
    have hne3 : p ≠ 3 := fun h => hno3 (h ▸ hmem)
    have hge2 := hpr.two_le
    have hodd := Nat.odd_iff.mp ho
    exact ⟨hpr, ho, by omega⟩
  have hlen : L.length = 3 := by simpa [L] using hcard
  have hbound := odd_primes_list_bound_3_ge5 L hsorted hprimes hlen
  rw [finset_sort_prod_eq u.primeFactors, finset_sort_map_prod_eq u.primeFactors (· - 1)] at hbound
  have heq := totient_prod_eq u hu0
  have hpos := prod_primeFactors_pos u
  have hmul : (240 * u) * (∏ p ∈ u.primeFactors, p) ≤ (385 * u.totient) * (∏ p ∈ u.primeFactors, p) := by
    calc
      (240 * u) * (∏ p ∈ u.primeFactors, p) = u * (240 * ∏ p ∈ u.primeFactors, p) := by ring
      _ ≤ u * (385 * ∏ p ∈ u.primeFactors, (p - 1)) := Nat.mul_le_mul_left u hbound
      _ = 385 * (u * ∏ p ∈ u.primeFactors, (p - 1)) := by ring
      _ = 385 * (u.totient * ∏ p ∈ u.primeFactors, p) := by rw [← heq]
      _ = (385 * u.totient) * (∏ p ∈ u.primeFactors, p) := by ring
  have hcancel : 240 * u ≤ 385 * u.totient := Nat.le_of_mul_le_mul_right hmul hpos
  omega

private lemma odd_three_primes_ge_105 {u : ℕ} (hu : Odd u) (hcard : 3 ≤ u.primeFactors.card) :
    105 ≤ u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let L := u.primeFactors.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt u.primeFactors
  have hlen : 3 ≤ L.length := by simpa [L] using hcard
  have hprod_le : L.prod ≤ u := by
    rw [finset_sort_prod_eq u.primeFactors]
    have hdvd : (∏ p ∈ u.primeFactors, p) ∣ u := by
      have hprod_u : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u :=
        (Nat.prod_primeFactors_pow_factorization hu0).symm
      conv_rhs => rw [← hprod_u]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have he : 1 ≤ u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact dvd_pow_self p (by omega)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd
  match hL : L with
  | p₁ :: p₂ :: p₃ :: rest =>
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
    have hm1 : p₁ ∈ u.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by change p₁ ∈ L; rw [hL]; simp)
    have hm2 : p₂ ∈ u.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by change p₂ ∈ L; rw [hL]; simp)
    have hm3 : p₃ ∈ u.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by change p₃ ∈ L; rw [hL]; simp)
    have ⟨hp1, ho1⟩ := odd_prime_of_mem_primeFactors hu hm1
    have ⟨hp2, ho2⟩ := odd_prime_of_mem_primeFactors hu hm2
    have ⟨hp3, ho3⟩ := odd_prime_of_mem_primeFactors hu hm3
    have hge1 : 3 ≤ p₁ := by have := hp1.two_le; have := Nat.odd_iff.mp ho1; omega
    have hge2 : 5 ≤ p₂ := by
      by_cases h3 : p₁ = 3
      · exact (odd_prime_next_ge hp2 (h3 ▸ h12)).1 rfl
      · have := Nat.odd_iff.mp ho1; omega
    have hge3 : 7 ≤ p₃ := by
      by_cases h5 : p₂ = 5
      · exact (odd_prime_next_ge hp3 (h5 ▸ h23)).2.1 rfl
      · have := Nat.odd_iff.mp ho2; omega
    have hrest_pos : 1 ≤ rest.prod := by
      apply List.one_le_prod_of_one_le
      intro x hx
      have hmx : x ∈ u.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by change x ∈ L; rw [hL]; simp [hx])
      exact (Nat.prime_of_mem_primeFactors hmx).pos
    have h105 : 105 ≤ (p₁ :: p₂ :: p₃ :: rest).prod := by
      simp only [List.prod_cons]
      calc 105 = 3 * (5 * (7 * 1)) := by norm_num
        _ ≤ p₁ * (p₂ * (p₃ * rest.prod)) :=
          Nat.mul_le_mul hge1 (Nat.mul_le_mul hge2 (Nat.mul_le_mul hge3 hrest_pos))
    omega
  | [] | [_] | [_, _] => simp at hlen

private lemma a_eq_zero_forces_six_primes {u : ℕ} (hu : Odd u)
    (hcard : 3 ≤ u.primeFactors.card)
    (eqn : sigma 1 u + 2 = 2 * (u + u.totient)) :
    6 ≤ u.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have hle5 : u.primeFactors.card ≤ 5 := by omega
  have hu105 := odd_three_primes_ge_105 hu hcard
  have hlt_prod := sigma_mul_totient_lt (by omega : 1 < u)
  have htot_lb := totient_lower_bound_le_five hu hle5
  have htot_pos : 0 < u.totient := Nat.totient_pos.mpr (by omega)
  have h1 : 2 * (u + u.totient) * u.totient = (sigma 1 u + 2) * u.totient := by rw [eqn]
  have h2 : 2 * (u + u.totient) * u.totient < u * u + 2 * u.totient := by nlinarith
  have htot_le : u.totient ≤ u := Nat.totient_le u
  nlinarith

private lemma three_primes_forces_three_dvd {u a : ℕ} (hu : Odd u)
    (hcard : u.primeFactors.card = 3)
    (eqn : (2 ^ (a + 1) - 1) * sigma 1 u + 2 = 2 ^ (a + 1) * (u + u.totient)) :
    3 ∈ u.primeFactors := by
  by_contra hno3
  have hu105 := odd_three_primes_ge_105 hu (by omega)
  have hgr := golden_ratio_bound (by omega : 1 < u) eqn
  have hlb := totient_lower_bound_three_no3 hu hcard hno3
  nlinarith

private lemma geom_sum_mod_four (p : ℕ) (_hp : Odd p) (k : ℕ) :
    (p % 4 = 1 → (∑ j ∈ range k, p ^ j) % 4 = k % 4) ∧
    (p % 4 = 3 → (∑ j ∈ range k, p ^ j) % 4 = if Even k then 0 else 1) := by
  constructor
  · intro hp1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih]
      have hpow : ∀ n : ℕ, p ^ n % 4 = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm, hp1]
      rw [hpow k]
      omega
  · intro hp3
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih]
      have hpow : ∀ n : ℕ, p ^ n % 4 = if Even n then 1 else 3 := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Nat.mul_mod, ihm, hp3]
          by_cases hm : Even m
          · have hnot : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
            simp [hm, hnot]
          · have hev : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
            simp [hm, hev]
      rw [hpow k]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
        simp [hk, hnot]
      · have hev : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
        simp [hk, hev]

private lemma euler_form_of_sigma_mod_four_eq_two {u : ℕ} (hu : Odd u)
    (hsig : sigma 1 u % 4 = 2) :
    ∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧
      ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hprod_sig : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) :=
    sigma_prod_primeFactors hu0
  have hex : ∃ p ∈ u.primeFactors, ¬ Even (u.factorization p) := by
    by_contra hall
    push Not at hall
    have hodd_sig : Odd (sigma 1 u) := by
      rw [hprod_sig]
      refine Finset.prod_induction (fun p => sigma 1 (p ^ u.factorization p))
        (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one ?_
      intro p hp
      have ⟨hpr, ho⟩ := odd_prime_of_mem_primeFactors hu hp
      rw [sigma_one_apply_prime_pow hpr, Nat.odd_iff, OMA.R_mo_342609_R2.odd_geom_mod p ho]
      obtain ⟨k, hk⟩ := hall p hp
      omega
    have := Nat.odd_iff.mp hodd_sig
    omega
  obtain ⟨p, hp, hpe_odd⟩ := hex
  have ⟨hpr, ho⟩ := odd_prime_of_mem_primeFactors hu hp
  have hp_dvd_sig : sigma 1 (p ^ u.factorization p) ∣ sigma 1 u := by
    rw [hprod_sig]
    exact Finset.dvd_prod_of_mem _ hp
  have hp_two : 2 ∣ sigma 1 (p ^ u.factorization p) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [sigma_one_apply_prime_pow hpr, OMA.R_mo_342609_R2.odd_geom_mod p ho]
    have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hpe_odd)
    omega
  have hother : ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q) := by
    intro q hq hqp
    by_contra hqe_odd
    have ⟨hqpr, hqo⟩ := odd_prime_of_mem_primeFactors hu hq
    have hq_two : 2 ∣ sigma 1 (q ^ u.factorization q) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [sigma_one_apply_prime_pow hqpr, OMA.R_mo_342609_R2.odd_geom_mod q hqo]
      have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hqe_odd)
      omega
    have hpair_dvd : sigma 1 (p ^ u.factorization p) * sigma 1 (q ^ u.factorization q) ∣ sigma 1 u := by
      rw [hprod_sig]
      have hsub : ({p, q} : Finset ℕ) ⊆ u.primeFactors := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => sigma 1 (x ^ u.factorization x)) hsub
      rwa [Finset.prod_pair hqp.symm] at this
    have h4 : 4 ∣ sigma 1 u := dvd_trans (mul_dvd_mul hp_two hq_two) hpair_dvd
    omega
  have hnot4 : ¬ (4 ∣ sigma 1 (p ^ u.factorization p)) := fun h4 => by
    have := dvd_trans h4 hp_dvd_sig
    omega
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp ho
    omega
  have hp1 : p % 4 = 1 := by
    rcases hp_mod with h1 | h3
    · exact h1
    · exfalso
      apply hnot4
      apply Nat.dvd_of_mod_eq_zero
      rw [sigma_one_apply_prime_pow hpr, (geom_sum_mod_four p ho _).2 h3]
      have hev : Even (u.factorization p + 1) := by
        rw [Nat.even_add_one]
        exact hpe_odd
      simp [hev]
  have he1 : u.factorization p % 4 = 1 := by
    have hmod := (geom_sum_mod_four p ho (u.factorization p + 1)).1 hp1
    rw [← sigma_one_apply_prime_pow hpr] at hmod
    have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hpe_odd)
    have : sigma 1 (p ^ u.factorization p) % 4 ≠ 0 := fun hz => hnot4 (Nat.dvd_of_mod_eq_zero hz)
    omega
  exact ⟨p, hp, hp1, he1, hother⟩

private lemma coprime_gcd_mersenne {u a : ℕ}
    (eqn : (2 ^ (a + 1) - 1) * sigma 1 u + 2 = 2 ^ (a + 1) * (u + u.totient)) :
    Nat.Coprime (Nat.gcd u u.totient) (2 ^ (a + 1) - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨d, hd_prime, hd_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hd_g : d ∣ Nat.gcd u u.totient := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
  have hd_m : d ∣ 2 ^ (a + 1) - 1 := dvd_trans hd_dvd (Nat.gcd_dvd_right _ _)
  have hd_u : d ∣ u := dvd_trans hd_g (Nat.gcd_dvd_left _ _)
  have hd_t : d ∣ u.totient := dvd_trans hd_g (Nat.gcd_dvd_right _ _)
  have hd_rhs : d ∣ 2 ^ (a + 1) * (u + u.totient) := dvd_mul_of_dvd_right (dvd_add hd_u hd_t) _
  have hd_lhs : d ∣ (2 ^ (a + 1) - 1) * sigma 1 u := dvd_mul_of_dvd_left hd_m _
  have hd_2 : d ∣ 2 := by
    rw [← eqn] at hd_rhs
    exact (Nat.dvd_add_right hd_lhs).mp hd_rhs
  have hd_eq2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp hd_2
  subst hd_eq2
  have hpow_even : Even (2 ^ (a + 1)) := by
    rw [pow_succ]
    exact even_two.mul_left _
  have hpow_pos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  have : (2 ^ (a + 1) - 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hpow_even
    omega
  omega

private lemma three_dvd_mersenne_of_odd {a : ℕ} (ha : Odd a) :
    3 ∣ 2 ^ (a + 1) - 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
    have : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [this, pow_mul]
    norm_num
    induction (k + 1) with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpos : 1 ≤ 2 ^ (2 * k + 1 + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsub : (2 ^ (2 * k + 1 + 1) - 1) + 1 = 2 ^ (2 * k + 1 + 1) := Nat.sub_add_cancel hpos
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- Hypothesis H1: Case `a = 0` with at least 6 distinct odd prime factors and `4 ∣ sigma 1 u`. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → 6 ≤ u.primeFactors.card → 4 ∣ sigma 1 u →
    u.totient * u.totient + u * u.totient < u * u →
    sigma 1 u + 2 ≠ 2 * (u + u.totient)

/-- Hypothesis H2: Case `ω(u) = 3` with `2 ≤ a`, `Even a`, `9 ∣ u`, and Euler-type factorization. -/
def H2 : Prop :=
  ∀ u a : ℕ, Odd u → u.primeFactors.card = 3 → 2 ≤ a → Even a → 9 ∣ u →
    sigma 1 u % 4 = 2 →
    (∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧
      ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q)) →
    u.totient * u.totient + u * u.totient < u * u →
    (2 ^ (a + 1) - 1) * sigma 1 u + 2 ≠ 2 ^ (a + 1) * (u + u.totient)

/-- Hypothesis H3: Case `4 ≤ ω(u)` with `1 ≤ a`, Euler-type factorization, and coprime gcd. -/
def H3 : Prop :=
  ∀ u a : ℕ, Odd u → 4 ≤ u.primeFactors.card → 1 ≤ a →
    sigma 1 u % 4 = 2 →
    (∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧
      ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q)) →
    Nat.Coprime (Nat.gcd u u.totient) (2 ^ (a + 1) - 1) →
    u.totient * u.totient + u * u.totient < u * u →
    (2 ^ (a + 1) - 1) * sigma 1 u + 2 ≠ 2 ^ (a + 1) * (u + u.totient)

theorem main : H1 → H2 → H3 → OMA.R_mo_342609_R2.H1 := by
  intro h₁ h₂ h₃ u a hu hcard eqn
  have hu105 := odd_three_primes_ge_105 hu hcard
  have hgr := golden_ratio_bound (by omega : 1 < u) eqn
  have hcop := coprime_gcd_mersenne eqn
  by_cases ha0 : a = 0
  · subst ha0
    have eqn0 : sigma 1 u + 2 = 2 * (u + u.totient) := by simpa using eqn
    have hcard6 := a_eq_zero_forces_six_primes hu hcard eqn0
    have h4 : 4 ∣ sigma 1 u := by
      have h2tot : 2 ∣ u.totient := (Nat.totient_even (by omega)).two_dvd
      obtain ⟨k, hk⟩ := h2tot
      obtain ⟨m, hm⟩ := hu
      omega
    exact h₁ u hu hcard6 h4 hgr eqn0
  · have ha1 : 1 ≤ a := by omega
    have h4pow : 4 ∣ 2 ^ (a + 1) := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, pow_add]
      norm_num
    have hsig_mod4 : sigma 1 u % 4 = 2 := by
      have hgt := sigma_gt_add_totient (by omega : 1 < u) eqn
      have hdvd_diff : 2 ^ (a + 1) * (sigma 1 u - u - u.totient) = sigma 1 u - 2 := by
        have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hu_le : u ≤ sigma 1 u := by omega
        have hut_le : u.totient ≤ sigma 1 u - u := by omega
        have h2_le : 2 ≤ sigma 1 u := by omega
        zify [h1, hu_le, hut_le, h2_le] at eqn ⊢
        linarith
      have h4_sub : 4 ∣ sigma 1 u - 2 := by
        rw [← hdvd_diff]
        exact dvd_mul_of_dvd_left h4pow _
      omega
    have heuler := euler_form_of_sigma_mod_four_eq_two hu hsig_mod4
    by_cases h3 : u.primeFactors.card = 3
    · have h3mem := three_primes_forces_three_dvd hu h3 eqn
      obtain ⟨p, hp, hp1, hpe1, hother⟩ := heuler
      have h3ne : (3 : ℕ) ≠ p := by omega
      have h3even := hother 3 h3mem h3ne
      have h3pos : 0 < u.factorization 3 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h3mem)
      have h3ge2 : 2 ≤ u.factorization 3 := by
        obtain ⟨k, hk⟩ := h3even
        omega
      have h9dvd : 9 ∣ u := by
        have hpow : 3 ^ 2 ∣ 3 ^ u.factorization 3 := Nat.pow_dvd_pow 3 h3ge2
        have hfac : 3 ^ u.factorization 3 ∣ u := Nat.ordProj_dvd u 3
        exact dvd_trans hpow hfac
      have h3tot : 3 ∣ u.totient := by
        have hpow_tot : (3 ^ u.factorization 3).totient ∣ u.totient :=
          Nat.totient_dvd_of_dvd (Nat.ordProj_dvd u 3)
        rw [Nat.totient_prime_pow Nat.prime_three h3pos] at hpow_tot
        have h3p : 3 ∣ 3 ^ (u.factorization 3 - 1) := dvd_pow_self 3 (by omega)
        exact dvd_trans (dvd_mul_of_dvd_left h3p _) hpow_tot
      have h3gcd : 3 ∣ Nat.gcd u u.totient := Nat.dvd_gcd (dvd_trans (by decide : 3 ∣ 9) h9dvd) h3tot
      have ha_even : Even a := by
        by_contra hnot
        have h3m := three_dvd_mersenne_of_odd (Nat.not_even_iff_odd.mp hnot)
        have h3one : 3 ∣ 1 := by
          rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
          exact Nat.dvd_gcd h3gcd h3m
        omega
      have ha2 : 2 ≤ a := by
        obtain ⟨k, hk⟩ := ha_even
        omega
      exact h₂ u a hu h3 ha2 ha_even h9dvd hsig_mod4 ⟨p, hp, hp1, hpe1, hother⟩ hgr eqn
    · have hcard4 : 4 ≤ u.primeFactors.card := by omega
      exact h₃ u a hu hcard4 ha1 hsig_mod4 heuler hcop hgr eqn

end OMA.R_mo_342609_R2_H1_R1
