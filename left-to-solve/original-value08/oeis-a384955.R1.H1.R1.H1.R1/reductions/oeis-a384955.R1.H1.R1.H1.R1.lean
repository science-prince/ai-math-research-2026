import OMAReductions.R_oeis_a384955_R1_H1_R1

-- Problem: oeis-a384955.R1.H1.R1.H1 (Reduction R1)
-- Unconditionally proves that every prime `p` with `11 ≤ p ≤ (Nat.digits 10 m).sum` divides `m`
-- whenever `a m = 10 ^ ((a m).factorization 5) * m`, and splits into the bounded digit-sum
-- regime `25 ≤ S ≤ 28` (`H1`) and the large digit-sum regime `29 ≤ S` (`H2`, carrying `29 ∣ m`
-- and full prime divisibility `∀ p, p.Prime → 11 ≤ p → p ≤ S → p ∣ m`).

namespace OMA.R_oeis_a384955_R1_H1_R1_H1_R1

open OMA.S_oeis_a384955

/-- Bounded digit-sum regime `25 ≤ (Nat.digits 10 m).sum ≤ 28`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 11685817 ∣ m → ¬5 ∣ m →
    25 ≤ (Nat.digits 10 m).sum → (Nat.digits 10 m).sum ≤ 28 →
    0 < (a m).factorization 5 →
    2 * ((Nat.digits 10 m).map (fun d =>
      if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1)).sum +
        (Nat.digits 5 (Nat.digits 10 m).sum).sum ≤
      4 * m.factorization 2 +
        4 * (Nat.digits 2 (Nat.digits 10 m).sum).sum →
    a m ≠ 10 ^ ((a m).factorization 5) * m

/-- Large digit-sum regime `29 ≤ (Nat.digits 10 m).sum`, strengthened with the unconditional
    divisibility `∀ p, p.Prime → 11 ≤ p → p ≤ (Nat.digits 10 m).sum → p ∣ m` (in particular
    `29 ∣ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → 11685817 ∣ m → 29 ∣ m → ¬5 ∣ m →
    29 ≤ (Nat.digits 10 m).sum →
    (∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ (Nat.digits 10 m).sum → p ∣ m) →
    0 < (a m).factorization 5 →
    2 * ((Nat.digits 10 m).map (fun d =>
      if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1)).sum +
        (Nat.digits 5 (Nat.digits 10 m).sum).sum ≤
      4 * m.factorization 2 +
        4 * (Nat.digits 2 (Nat.digits 10 m).sum).sum →
    a m ≠ 10 ^ ((a m).factorization 5) * m

private lemma prod_factorial_dvd_sum_factorial (ds : List ℕ) :
    (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 : d.factorial * (tl.map Nat.factorial).prod ∣ d.factorial * tl.sum.factorial :=
      Nat.mul_dvd_mul_left d.factorial ih
    exact dvd_trans h1 (Nat.factorial_mul_factorial_dvd_factorial_add d tl.sum)

private lemma not_dvd_prod_factorial_of_lt {p : ℕ} (hp : p.Prime) {ds : List ℕ}
    (hlt : ∀ d ∈ ds, d < p) : ¬ p ∣ (ds.map Nat.factorial).prod := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact hp.not_dvd_one
  | cons d tl ih =>
    simp only [List.map_cons, List.prod_cons]
    intro hdvd
    rcases hp.dvd_mul.1 hdvd with h1 | h2
    · have hle : p ≤ d := hp.dvd_factorial.1 h1
      have hd_lt : d < p := hlt d (List.mem_cons_self)
      omega
    · exact ih (fun x hx => hlt x (List.mem_cons_of_mem d hx)) h2

private lemma prime_dvd_m_of_eq {m p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpS : p ≤ (Nat.digits 10 m).sum)
    (heq : a m = 10 ^ ((a m).factorization 5) * m) : p ∣ m := by
  set ds := Nat.digits 10 m
  have hdvd_fac : (ds.map Nat.factorial).prod ∣ ds.sum.factorial :=
    prod_factorial_dvd_sum_factorial ds
  have ha_mul : a m * (ds.map Nat.factorial).prod = ds.sum.factorial := by
    unfold a
    exact Nat.div_mul_cancel hdvd_fac
  have hp_dvd_S : p ∣ ds.sum.factorial := hp.dvd_factorial.2 hpS
  rw [← ha_mul] at hp_dvd_S
  have hp_not_den : ¬ p ∣ (ds.map Nat.factorial).prod := by
    apply not_dvd_prod_factorial_of_lt hp
    intro d hd
    have hd10 : d < 10 := Nat.digits_lt_base (by decide) hd
    omega
  have hp_dvd_a : p ∣ a m := (hp.dvd_mul.1 hp_dvd_S).resolve_right hp_not_den
  rw [heq] at hp_dvd_a
  have hcop : p.Coprime (10 ^ ((a m).factorization 5)) := by
    apply Nat.Coprime.pow_right
    rw [hp.coprime_iff_not_dvd]
    intro h10
    have hle : p ≤ 10 := Nat.le_of_dvd (by decide) h10
    omega
  exact hcop.dvd_of_dvd_mul_left hp_dvd_a

theorem main : H1 → H2 → OMA.R_oeis_a384955_R1_H1_R1.H1 := by
  intro h1 h2 m hm hd h5 hS hfac hineq heq
  by_cases hle : (Nat.digits 10 m).sum ≤ 28
  · exact h1 m hm hd h5 hS hle hfac hineq heq
  · have h29 : 29 ≤ (Nat.digits 10 m).sum := by omega
    have hall : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ (Nat.digits 10 m).sum → p ∣ m :=
      fun p hp hp11 hpS => prime_dvd_m_of_eq hp hp11 hpS heq
    have hd29 : 29 ∣ m := hall 29 (by decide) (by omega) h29
    exact h2 m hm hd hd29 h5 h29 hall hfac hineq heq

end OMA.R_oeis_a384955_R1_H1_R1_H1_R1
