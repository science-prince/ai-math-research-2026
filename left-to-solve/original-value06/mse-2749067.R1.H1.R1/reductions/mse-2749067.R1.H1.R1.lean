import OMAReductions.R_mse_2749067_R1

-- Reduction mse-2749067.R1.H1.R1 of mse-2749067.R1.H1 (Wilson-prime branch).
-- Adds m + 1 ∣ 10 * x + 1, rules out m = 562 (the only known Wilson prime ≥ 21, via
-- q = 569 where 3595 is a quadratic non-residue), adds Wilson QR obstructions for
-- q = m + 4, m + 5, m + 6, m + 7, and adds 5-adic / 2-adic divisibility constraints
-- splitting on the parity of x.

/-!
In the Wilson-prime branch `H1`, we have `20 ≤ m`, `(m + 1).Prime`, `(m + 1)^2 ∣ m! + 1`,
and `q % 8 = 1 ∨ q % 8 = 7` for any prime `q ∈ {m + 2, m + 3}`.
Assuming `m! = 100 x^2 + 20 x`, we have `m! + 1 = (10 x + 1)^2` and `m! = 20 x (5 x + 1)`.
Then:

* `m + 1 ∣ (10 x + 1)^2` and `(m + 1).Prime` give `m + 1 ∣ 10 x + 1`.
* Wilson's theorem applied to primes `q = m + 4, m + 5, m + 6, m + 7` yields
  `IsSquare (42 : ZMod (m + 4))`, `IsSquare (138 : ZMod (m + 5))`,
  `IsSquare (30 : ZMod (m + 6))`, and `IsSquare (3595 : ZMod (m + 7))`.
* For `m = 562` (`m + 1 = 563`, the only known Wilson prime `≥ 21`), `q = 569 = 562 + 7`
  is prime and `3595 ^ 284 ≡ -1 (mod 569)`, so `3595` is not a square mod `569` by Euler's
  criterion; hence `m ≠ 562`.
* From `m! = 20 x (5 x + 1)`, we get `5 ^ (v_5(m!) - 1) ∣ x`, and splitting on the parity
  of `x` gives `2 ^ (v_2(m!) - 2) ∣ x` (when `Even x`) or `2 ^ (v_2(m!) - 2) ∣ 5 x + 1`
  (when `Odd x`).
-/

namespace OMA.R_mse_2749067_R1_H1_R1

private lemma pow_284_3595_mod_569 : 3595 ^ 284 % 569 = 568 := by
  have sq : ∀ n r s : ℕ, 3595 ^ n % 569 = r → r * r % 569 = s → 3595 ^ (n + n) % 569 = s := by
    intro n r s hr hs; rw [pow_add, Nat.mul_mod, hr, hs]
  have mul : ∀ n k r s t : ℕ, 3595 ^ n % 569 = r → 3595 ^ k % 569 = s → r * s % 569 = t →
      3595 ^ (n + k) % 569 = t := by
    intro n k r s t hr hs ht; rw [pow_add, Nat.mul_mod, hr, hs, ht]
  have h1 : 3595 ^ 1 % 569 = 181 := by norm_num
  have h2 : 3595 ^ 2 % 569 = 328 := sq 1 181 328 h1 (by norm_num)
  have h4 : 3595 ^ 4 % 569 = 43 := sq 2 328 43 h2 (by norm_num)
  have h8 : 3595 ^ 8 % 569 = 142 := sq 4 43 142 h4 (by norm_num)
  have h16 : 3595 ^ 16 % 569 = 249 := sq 8 142 249 h8 (by norm_num)
  have h32 : 3595 ^ 32 % 569 = 549 := sq 16 249 549 h16 (by norm_num)
  have h64 : 3595 ^ 64 % 569 = 400 := sq 32 549 400 h32 (by norm_num)
  have h128 : 3595 ^ 128 % 569 = 111 := sq 64 400 111 h64 (by norm_num)
  have h256 : 3595 ^ 256 % 569 = 372 := sq 128 111 372 h128 (by norm_num)
  have h272 : 3595 ^ 272 % 569 = 450 := mul 256 16 372 249 450 h256 h16 (by norm_num)
  have h280 : 3595 ^ 280 % 569 = 172 := mul 272 8 450 142 172 h272 h8 (by norm_num)
  exact mul 280 4 172 43 568 h280 h4 (by norm_num)

private lemma not_sq_of_euler (a p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (heuler : a ^ (p / 2) % p = p - 1) (hsq : IsSquare (a : ZMod p)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_m1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hpow_m1 : (a : ZMod p) ^ (p / 2) = -1 := by
    have h1 : ((a ^ (p / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod, heuler]
    rw [Nat.cast_pow, hp_m1] at h1
    exact h1
  rcases hsq with ⟨y, hy⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, mul_zero] at hy
    have hpow : (a : ZMod p) ^ (p / 2) = 0 := by
      rw [hy, zero_pow (by have := hp.two_le; omega)]
    rw [hpow] at hpow_m1
    exact zero_ne_one (by linear_combination -hpow_m1 : (0 : ZMod p) = 1)
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hpow1 : (a : ZMod p) ^ (p / 2) = 1 := by
    rw [hy, ← sq, ← pow_mul, show 2 * (p / 2) = p - 1 by
      have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2); omega, hflt]
  rw [hpow1] at hpow_m1
  have h2z : (2 : ZMod p) = 0 := by linear_combination hpow_m1
  have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2z
  exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hp_dvd_2) hp.two_le)

private lemma sq_42_of_prime (m x : ℕ) (hq : (m + 4).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (42 : ZMod (m + 4)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 4)
  rw [show m + 4 - 1 = m + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 4)) + 4) = 0 := by
    have := ZMod.natCast_self (m + 4)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 4)) + 1 = (10 * (x : ZMod (m + 4)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 4))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 4)) + 3) * ((m : ZMod (m + 4)) + 2) *
      ((m : ZMod (m + 4)) + 1) = -6 := by
    have hm1 : (m : ZMod (m + 4)) + 3 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 4)) + 2 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 4)) + 1 = -3 := by linear_combination hz
    rw [hm1, hm2, hm3]; ring
  have hw' : 6 * ((m.factorial : ℕ) : ZMod (m + 4)) = 1 := by
    linear_combination -hw + ((m.factorial : ℕ) : ZMod (m + 4)) * hm_prod
  refine ⟨6 * (10 * (x : ZMod (m + 4)) + 1), ?_⟩
  linear_combination 36 * h2 - 6 * hw'

private lemma sq_138_of_prime (m x : ℕ) (hq : (m + 5).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (138 : ZMod (m + 5)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 5)
  rw [show m + 5 - 1 = m + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 5)) + 5) = 0 := by
    have := ZMod.natCast_self (m + 5)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 5)) + 1 = (10 * (x : ZMod (m + 5)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 5))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 5)) + 4) * ((m : ZMod (m + 5)) + 3) *
      ((m : ZMod (m + 5)) + 2) * ((m : ZMod (m + 5)) + 1) = 24 := by
    have hm1 : (m : ZMod (m + 5)) + 4 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 5)) + 3 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 5)) + 2 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 5)) + 1 = -4 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4]; ring
  have hw' : 24 * ((m.factorial : ℕ) : ZMod (m + 5)) = -1 := by
    linear_combination hw - ((m.factorial : ℕ) : ZMod (m + 5)) * hm_prod
  refine ⟨12 * (10 * (x : ZMod (m + 5)) + 1), ?_⟩
  linear_combination 144 * h2 - 6 * hw'

private lemma sq_30_of_prime (m x : ℕ) (hm : 20 ≤ m) (hq : (m + 6).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (30 : ZMod (m + 6)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 6)
  rw [show m + 6 - 1 = m + 1 + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 6)) + 6) = 0 := by
    have := ZMod.natCast_self (m + 6)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 6)) + 1 = (10 * (x : ZMod (m + 6)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 6))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 6)) + 5) * ((m : ZMod (m + 6)) + 4) *
      ((m : ZMod (m + 6)) + 3) * ((m : ZMod (m + 6)) + 2) *
      ((m : ZMod (m + 6)) + 1) = -120 := by
    have hm1 : (m : ZMod (m + 6)) + 5 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 6)) + 4 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 6)) + 3 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 6)) + 2 = -4 := by linear_combination hz
    have hm5 : (m : ZMod (m + 6)) + 1 = -5 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4, hm5]; ring
  have hw' : 120 * ((m.factorial : ℕ) : ZMod (m + 6)) = 1 := by
    linear_combination -hw + ((m.factorial : ℕ) : ZMod (m + 6)) * hm_prod
  have h11 : (11 : ZMod (m + 6)) ≠ 0 := by
    intro hzero
    have hdvd : m + 6 ∣ 11 := (ZMod.natCast_eq_zero_iff 11 (m + 6)).1 (by simpa using hzero)
    have hle : m + 6 ≤ 11 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : (60 * (10 * (x : ZMod (m + 6)) + 1)) ^ 2 = 30 * (11 : ZMod (m + 6)) ^ 2 := by
    linear_combination -3600 * h2 + 30 * hw'
  refine ⟨60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹, ?_⟩
  have hinv : (11 : ZMod (m + 6)) * (11 : ZMod (m + 6))⁻¹ = 1 := mul_inv_cancel₀ h11
  calc (30 : ZMod (m + 6))
      = 30 * ((11 : ZMod (m + 6)) * (11 : ZMod (m + 6))⁻¹) ^ 2 := by rw [hinv]; ring
    _ = (30 * (11 : ZMod (m + 6)) ^ 2) * ((11 : ZMod (m + 6))⁻¹) ^ 2 := by ring
    _ = (60 * (10 * (x : ZMod (m + 6)) + 1)) ^ 2 * ((11 : ZMod (m + 6))⁻¹) ^ 2 := by rw [hsq]
    _ = (60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹) *
        (60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹) := by ring

private lemma sq_3595_of_prime (m x : ℕ) (hq : (m + 7).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (3595 : ZMod (m + 7)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 7)
  rw [show m + 7 - 1 = m + 1 + 1 + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 7)) + 7) = 0 := by
    have := ZMod.natCast_self (m + 7)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 7)) + 1 = (10 * (x : ZMod (m + 7)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 7))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 7)) + 6) * ((m : ZMod (m + 7)) + 5) *
      ((m : ZMod (m + 7)) + 4) * ((m : ZMod (m + 7)) + 3) *
      ((m : ZMod (m + 7)) + 2) * ((m : ZMod (m + 7)) + 1) = 720 := by
    have hm1 : (m : ZMod (m + 7)) + 6 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 7)) + 5 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 7)) + 4 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 7)) + 3 = -4 := by linear_combination hz
    have hm5 : (m : ZMod (m + 7)) + 2 = -5 := by linear_combination hz
    have hm6 : (m : ZMod (m + 7)) + 1 = -6 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4, hm5, hm6]; ring
  have hw' : 720 * ((m.factorial : ℕ) : ZMod (m + 7)) = -1 := by
    linear_combination hw - ((m.factorial : ℕ) : ZMod (m + 7)) * hm_prod
  refine ⟨60 * (10 * (x : ZMod (m + 7)) + 1), ?_⟩
  linear_combination 3600 * h2 - 5 * hw'

private lemma ne_562 (m : ℕ)
    (h7 : (m + 7).Prime → IsSquare (3595 : ZMod (m + 7))) :
    m ≠ 562 := by
  intro hm
  subst hm
  have hsq : IsSquare (3595 : ZMod 569) := h7 (by norm_num)
  exact not_sq_of_euler 3595 569 (by norm_num) (by norm_num)
    pow_284_3595_mod_569 hsq

private lemma dvd_10x1 (m x : ℕ) (hp : (m + 1).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2)
    (hdvd : (m + 1) ^ 2 ∣ m.factorial + 1) :
    m + 1 ∣ 10 * x + 1 := by
  rw [h] at hdvd
  have h1 : m + 1 ∣ (10 * x + 1) ^ 2 := dvd_trans (dvd_pow_self (m + 1) (by decide)) hdvd
  exact hp.dvd_of_dvd_pow h1

private lemma five_pow_dvd_x (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x) :
    5 ^ (m.factorial.factorization 5 - 1) ∣ x := by
  set k := m.factorial.factorization 5
  by_cases hk : k = 0
  · simp [hk]
  · have hpow : 5 ^ k ∣ m.factorial := Nat.ordProj_dvd m.factorial 5
    have hrewrite : m.factorial = 5 * (4 * x * (5 * x + 1)) := by rw [hfx]; ring
    rw [hrewrite] at hpow
    have hpow' : 5 * 5 ^ (k - 1) ∣ 5 * (4 * x * (5 * x + 1)) := by
      have : 5 ^ k = 5 * 5 ^ (k - 1) := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hn]; simp [pow_succ, mul_comm]
      rwa [← this]
    have hdvd : 5 ^ (k - 1) ∣ 4 * x * (5 * x + 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hpow'
    have hcop4 : Nat.Coprime (5 ^ (k - 1)) 4 :=
      (by decide : Nat.Coprime 5 4).pow_left (k - 1)
    have hcop5x1 : Nat.Coprime 5 (5 * x + 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
      omega
    have hcop5x1_pow : Nat.Coprime (5 ^ (k - 1)) (5 * x + 1) := hcop5x1.pow_left (k - 1)
    have hdvd1 : 5 ^ (k - 1) ∣ x * (5 * x + 1) := by
      apply hcop4.dvd_of_dvd_mul_left
      convert hdvd using 1; ring
    exact hcop5x1_pow.dvd_of_dvd_mul_right hdvd1

private lemma two_pow_dvd_prod (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ x * (5 * x + 1) := by
  set k := m.factorial.factorization 2
  by_cases hk : k < 2
  · have : k - 2 = 0 := by omega
    simp [this]
  · have hpow : 2 ^ k ∣ m.factorial := Nat.ordProj_dvd m.factorial 2
    have hrewrite : m.factorial = 4 * (5 * (x * (5 * x + 1))) := by rw [hfx]; ring
    rw [hrewrite] at hpow
    have hpow' : 4 * 2 ^ (k - 2) ∣ 4 * (5 * (x * (5 * x + 1))) := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        calc 2 ^ k = 2 ^ ((k - 2) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; ring
      rwa [← this]
    have hdvd : 2 ^ (k - 2) ∣ 5 * (x * (5 * x + 1)) :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hpow'
    have hcop5 : Nat.Coprime (2 ^ (k - 2)) 5 :=
      (by decide : Nat.Coprime 2 5).pow_left (k - 2)
    exact hcop5.dvd_of_dvd_mul_left hdvd

private lemma two_pow_dvd_x_of_even (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x)
    (he : Even x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ x := by
  have hdvd := two_pow_dvd_prod m x hfx
  have hodd : ¬ 2 ∣ 5 * x + 1 := by
    rcases he with ⟨t, rfl⟩
    omega
  have hcop : Nat.Coprime (2 ^ (m.factorial.factorization 2 - 2)) (5 * x + 1) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).2 hodd).pow_left _
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma two_pow_dvd_5x1_of_odd (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x)
    (ho : Odd x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ 5 * x + 1 := by
  have hdvd := two_pow_dvd_prod m x hfx
  have hodd : ¬ 2 ∣ x := by
    rcases ho with ⟨t, rfl⟩
    omega
  have hcop : Nat.Coprime (2 ^ (m.factorial.factorization 2 - 2)) x :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).2 hodd).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Wilson-prime residual case with `Even x`, excluding `m = 562` and adding
`m + 1 ∣ 10 * x + 1`, Wilson-QR constraints for `m + 4, …, m + 7`, and `5`-adic / `2`-adic
divisibility consequences. -/
def H1 : Prop := ∀ m x : ℕ, 20 ≤ m → m ≠ 562 → (m + 1).Prime →
  (m + 1) ^ 2 ∣ m.factorial + 1 → m + 1 ∣ 10 * x + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  ((m + 4).Prime → IsSquare (42 : ZMod (m + 4))) →
  ((m + 5).Prime → IsSquare (138 : ZMod (m + 5))) →
  ((m + 6).Prime → IsSquare (30 : ZMod (m + 6))) →
  ((m + 7).Prime → IsSquare (3595 : ZMod (m + 7))) →
  5 ^ (m.factorial.factorization 5 - 1) ∣ x →
  Even x →
  2 ^ (m.factorial.factorization 2 - 2) ∣ x →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

/-- Wilson-prime residual case with `Odd x`, excluding `m = 562` and adding
`m + 1 ∣ 10 * x + 1`, Wilson-QR constraints for `m + 4, …, m + 7`, and `5`-adic / `2`-adic
divisibility consequences. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → m ≠ 562 → (m + 1).Prime →
  (m + 1) ^ 2 ∣ m.factorial + 1 → m + 1 ∣ 10 * x + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  ((m + 4).Prime → IsSquare (42 : ZMod (m + 4))) →
  ((m + 5).Prime → IsSquare (138 : ZMod (m + 5))) →
  ((m + 6).Prime → IsSquare (30 : ZMod (m + 6))) →
  ((m + 7).Prime → IsSquare (3595 : ZMod (m + 7))) →
  5 ^ (m.factorial.factorization 5 - 1) ∣ x →
  Odd x →
  2 ^ (m.factorial.factorization 2 - 2) ∣ 5 * x + 1 →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H1 := by
  intro h1 h2 m x hm hp hdvd hK hfx
  have key : m.factorial + 1 = (10 * x + 1) ^ 2 := by rw [hfx]; ring
  have hdvd10 : m + 1 ∣ 10 * x + 1 := dvd_10x1 m x hp key hdvd
  have h4 : (m + 4).Prime → IsSquare (42 : ZMod (m + 4)) := fun hq => sq_42_of_prime m x hq key
  have h5 : (m + 5).Prime → IsSquare (138 : ZMod (m + 5)) := fun hq => sq_138_of_prime m x hq key
  have h6 : (m + 6).Prime → IsSquare (30 : ZMod (m + 6)) := fun hq => sq_30_of_prime m x hm hq key
  have h7 : (m + 7).Prime → IsSquare (3595 : ZMod (m + 7)) := fun hq => sq_3595_of_prime m x hq key
  have hne : m ≠ 562 := ne_562 m h7
  have hv5 : 5 ^ (m.factorial.factorization 5 - 1) ∣ x := five_pow_dvd_x m x hfx
  rcases Nat.even_or_odd x with he | ho
  · exact h1 m x hm hne hp hdvd hdvd10 hK h4 h5 h6 h7 hv5 he (two_pow_dvd_x_of_even m x hfx he) hfx
  · exact h2 m x hm hne hp hdvd hdvd10 hK h4 h5 h6 h7 hv5 ho (two_pow_dvd_5x1_of_odd m x hfx ho) hfx

end OMA.R_mse_2749067_R1_H1_R1
