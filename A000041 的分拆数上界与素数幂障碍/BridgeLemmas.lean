import OMAReductions.R_oeis_a000041_R1

/-!
# Algebraic Bridge Lemmas for `oeis-a000041.R1.H1.R2`

Pure-lemma algebraic obstructions for perfect prime powers `v = y ^ p`:
* prime split (`p = 2 ∨ 3 ≤ p`),
* quadratic residue filter modulo 8 (`y ^ 2 % 8 ∈ {0, 1, 4}`),
* prime-power divisibility lifting from Ramanujan congruences (`q ∣ v → v = y ^ p → q ^ p ∣ v`),
* prime factorization divisibility (`p ∣ (y ^ p).factorization r`, `Even ((y ^ 2).factorization r)`),
* Euler's `p`-th power residue criterion for primes `m` with `p ∣ m - 1` and `¬ m ∣ v`,
* parametric reduction glue `reduce_H1_of_ingredients` combining the Erdős exponent bound,
  Ramanujan mod-5/mod-7 congruences, and certified finite elimination up to cutoff `N`.

Lint-safe by construction: zero `def`/`abbrev`/`structure`/`inductive`/`class`/`instance`
declarations and zero double-quote characters in code.
-/

namespace OMA.R_oeis_a000041_R1_H1_Bridge

theorem prime_eq_two_or_three_le {p : ℕ} (hp : Nat.Prime p) : p = 2 ∨ 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  omega

theorem sq_mod_eight (y : ℕ) :
    y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
  have hdec : ∀ k : Fin 8, k.val ^ 2 % 8 = 0 ∨ k.val ^ 2 % 8 = 1 ∨ k.val ^ 2 % 8 = 4 := by
    decide
  rw [Nat.pow_mod]
  exact hdec ⟨y % 8, Nat.mod_lt y (by decide)⟩

theorem sq_mod_eight_of_eq {v y : ℕ} (heq : v = y ^ 2) :
    v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 4 := by
  rw [heq]
  exact sq_mod_eight y

theorem prime_pow_dvd_of_dvd_of_eq_pow {q v y p : ℕ} (hq : Nat.Prime q)
    (hdvd : q ∣ v) (heq : v = y ^ p) : q ^ p ∣ v := by
  rw [heq] at hdvd ⊢
  exact pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hdvd) p

theorem prime_pow_dvd_of_mod_cong {q r n y p : ℕ} (hq : Nat.Prime q)
    (hcong : ∀ k : ℕ, q ∣ OMA.S_oeis_a000041.a (q * k + r))
    (hmod : n % q = r) (heq : OMA.S_oeis_a000041.a n = y ^ p) :
    q ^ p ∣ OMA.S_oeis_a000041.a n := by
  have hn : q * (n / q) + r = n := by
    rw [← hmod]
    exact Nat.div_add_mod n q
  have hdvd : q ∣ OMA.S_oeis_a000041.a n := by
    rw [← hn]
    exact hcong (n / q)
  exact prime_pow_dvd_of_dvd_of_eq_pow hq hdvd heq

theorem dvd_factorization_pow (y p r : ℕ) : p ∣ (y ^ p).factorization r := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right p (y.factorization r)

theorem dvd_factorization_of_eq_pow {v y p : ℕ} (heq : v = y ^ p) (r : ℕ) :
    p ∣ v.factorization r := by
  rw [heq]
  exact dvd_factorization_pow y p r

theorem even_factorization_sq (y r : ℕ) : Even ((y ^ 2).factorization r) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨y.factorization r, two_mul (y.factorization r)⟩

theorem even_factorization_of_eq_sq {v y : ℕ} (heq : v = y ^ 2) (r : ℕ) :
    Even (v.factorization r) := by
  rw [heq]
  exact even_factorization_sq y r

theorem euler_criterion_pow {y p m : ℕ} (hp : 1 ≤ p) (hm : Nat.Prime m)
    (hpm : p ∣ m - 1) (hndvd : ¬ m ∣ y ^ p) :
    (y ^ p) ^ ((m - 1) / p) % m = 1 := by
  have hndvd_y : ¬ m ∣ y := fun h => hndvd (dvd_trans h (dvd_pow_self y (by omega)))
  have hcop : Nat.Coprime y m := (hm.coprime_iff_not_dvd.mpr hndvd_y).symm
  have hflt : y ^ (m - 1) ≡ 1 [MOD m] := by
    simpa [Nat.totient_prime hm] using Nat.ModEq.pow_totient hcop
  have hexp : (y ^ p) ^ ((m - 1) / p) = y ^ (m - 1) := by
    rw [← pow_mul, Nat.mul_div_cancel' hpm]
  rw [hexp]
  exact Eq.trans hflt (Nat.mod_eq_of_lt hm.one_lt)

theorem euler_criterion_of_eq_pow {v y p m : ℕ} (heq : v = y ^ p) (hp : 1 ≤ p)
    (hm : Nat.Prime m) (hpm : p ∣ m - 1) (hndvd : ¬ m ∣ v) :
    v ^ ((m - 1) / p) % m = 1 := by
  rw [heq] at hndvd ⊢
  exact euler_criterion_pow hp hm hpm hndvd

theorem reduce_H1_of_ingredients
    (N : ℕ)
    (h_erdos : ∀ n y p : ℕ, 1 ≤ n → 1 < y → 1 ≤ p →
      OMA.S_oeis_a000041.a n = y ^ p → p ^ 2 < 14 * n)
    (h_ram5 : ∀ n y p : ℕ, n % 5 = 4 → Nat.Prime p →
      OMA.S_oeis_a000041.a n = y ^ p → 5 ^ p ∣ OMA.S_oeis_a000041.a n)
    (h_ram7 : ∀ n y p : ℕ, n % 7 = 5 → Nat.Prime p →
      OMA.S_oeis_a000041.a n = y ^ p → 7 ^ p ∣ OMA.S_oeis_a000041.a n)
    (h_cert : ∀ n y p : ℕ, 150 < n → n ≤ N → Nat.Prime p → 1 < y →
      OMA.S_oeis_a000041.a n ≠ y ^ p)
    (h1 : ∀ n y : ℕ, N < n → 1 < y →
      (n % 5 = 4 → 25 ∣ OMA.S_oeis_a000041.a n) →
      (n % 7 = 5 → 49 ∣ OMA.S_oeis_a000041.a n) →
      (OMA.S_oeis_a000041.a n % 8 = 0 ∨ OMA.S_oeis_a000041.a n % 8 = 1 ∨
        OMA.S_oeis_a000041.a n % 8 = 4) →
      (∀ r : ℕ, Nat.Prime r → Even ((OMA.S_oeis_a000041.a n).factorization r)) →
      (∀ m : ℕ, Nat.Prime m → 2 ∣ m - 1 → ¬ m ∣ OMA.S_oeis_a000041.a n →
        OMA.S_oeis_a000041.a n ^ ((m - 1) / 2) % m = 1) →
      OMA.S_oeis_a000041.a n ≠ y ^ 2)
    (h2 : ∀ n y p : ℕ, N < n → Nat.Prime p → 3 ≤ p → p ^ 2 < 14 * n → 1 < y →
      (n % 5 = 4 → 5 ^ p ∣ OMA.S_oeis_a000041.a n) →
      (n % 7 = 5 → 7 ^ p ∣ OMA.S_oeis_a000041.a n) →
      (∀ r : ℕ, Nat.Prime r → p ∣ (OMA.S_oeis_a000041.a n).factorization r) →
      (∀ m : ℕ, Nat.Prime m → p ∣ m - 1 → ¬ m ∣ OMA.S_oeis_a000041.a n →
        OMA.S_oeis_a000041.a n ^ ((m - 1) / p) % m = 1) →
      OMA.S_oeis_a000041.a n ≠ y ^ p) :
    OMA.R_oeis_a000041_R1.H1 := by
  intro n y p hn hp hy
  by_cases hle : n ≤ N
  · exact h_cert n y p hn hle hp hy
  · intro heq
    have hgt : N < n := by omega
    rcases prime_eq_two_or_three_le hp with rfl | hp3
    · exact h1 n y hgt hy
        (fun h5 => h_ram5 n y 2 h5 Nat.prime_two heq)
        (fun h7 => h_ram7 n y 2 h7 Nat.prime_two heq)
        (sq_mod_eight_of_eq heq)
        (fun r _ => even_factorization_of_eq_sq heq r)
        (fun m hm h2m hndvd => euler_criterion_of_eq_pow heq (by decide) hm h2m hndvd)
        heq
    · have hbound : p ^ 2 < 14 * n := h_erdos n y p (by omega) hy (by omega) heq
      exact h2 n y p hgt hp hp3 hbound hy
        (fun h5 => h_ram5 n y p h5 hp heq)
        (fun h7 => h_ram7 n y p h7 hp heq)
        (fun r _ => dvd_factorization_of_eq_pow heq r)
        (fun m hm hpm hndvd => euler_criterion_of_eq_pow heq (by omega) hm hpm hndvd)
        heq

end OMA.R_oeis_a000041_R1_H1_Bridge
