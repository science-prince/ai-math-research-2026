import FormalConjectures.ErdosProblems.«398»

/-! Complete divisor criterion and prime-power obstructions for Brown's equation.
The open parent conjecture is used only by the separate type guard. -/
namespace Erdos398.BrownFactorization

theorem half_factorization {n m : ℕ} (hn : 4 ≤ n)
    (hm : n.factorial + 1 = m ^ 2) :
    ∃ a : ℕ, 0 < a ∧ m = 2 * a + 1 ∧
      n.factorial = 4 * (a * (a + 1)) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by decide : 0 < 4) hn
  rcases Nat.even_or_odd' m with ⟨a, ha | ha⟩
  · rw [ha, hc] at hm
    ring_nf at hm
    omega
  · have hf : n.factorial = 4 * (a * (a + 1)) := by
      rw [ha] at hm
      nlinarith
    have hpos := Nat.factorial_pos n
    refine ⟨a, ?_, ha, hf⟩
    by_contra h
    have : a = 0 := by omega
    simp [this] at hf
    omega

theorem unitary_divisor_criterion (n : ℕ) (hn : 4 ≤ n) :
    (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔
      ∃ d ∈ (n.factorial / 4).divisors,
        d + 1 = (n.factorial / 4) / d ∧
        Nat.Coprime d ((n.factorial / 4) / d) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨a, ha, _, hf⟩ := half_factorization hn hm
    have hq : n.factorial / 4 = a * (a + 1) := by omega
    have hd : (n.factorial / 4) / a = a + 1 := by
      rw [hq, Nat.mul_div_cancel_left _ ha]
    refine ⟨a, Nat.mem_divisors.mpr ?_, hd.symm, ?_⟩
    · exact ⟨hq ▸ dvd_mul_right a (a + 1), by rw [hq]; positivity⟩
    · rw [hd]
      simp
  · rintro ⟨d, hd, he, _⟩
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hprod := Nat.mul_div_cancel' hdvd
    have hfour := Nat.dvd_factorial (by decide : 0 < 4) hn
    have hfactor := Nat.mul_div_cancel' hfour
    refine ⟨2 * d + 1, ?_⟩
    rw [← he] at hprod
    nlinarith

theorem prime_power_block {a b p k : ℕ} (hab : Nat.Coprime a b)
    (hp : Nat.Prime p) (hk : 0 < k) (h : p ^ k ∣ a * b) :
    (p ^ k ∣ a ∧ ¬ p ∣ b) ∨ (p ^ k ∣ b ∧ ¬ p ∣ a) := by
  have hpp : IsPrimePow (p ^ k) :=
    (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
  rcases (hab.isPrimePow_dvd_mul hpp).mp h with h | h
  · refine Or.inl ⟨h, ?_⟩
    intro hb
    have ha : p ∣ a := (dvd_pow_self p (by omega : k ≠ 0)).trans h
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  · refine Or.inr ⟨h, ?_⟩
    intro ha
    have hb : p ∣ b := (dvd_pow_self p (by omega : k ≠ 0)).trans h
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

theorem all_prime_power_blocks {n m : ℕ} (hn : 4 ≤ n)
    (hm : n.factorial + 1 = m ^ 2) :
    ∃ a : ℕ, m = 2 * a + 1 ∧
      ∀ p k : ℕ, Nat.Prime p → 0 < k → p ^ k ∣ n.factorial / 4 →
        (p ^ k ∣ a ∧ ¬ p ∣ a + 1) ∨
        (p ^ k ∣ a + 1 ∧ ¬ p ∣ a) := by
  obtain ⟨a, _, hm, hf⟩ := half_factorization hn hm
  refine ⟨a, hm, fun p k hp hk h => ?_⟩
  have hq : n.factorial / 4 = a * (a + 1) := by omega
  exact prime_power_block (by simp) hp hk (hq ▸ h)

theorem two_adic_split {n m : ℕ} (hn : 4 ≤ n)
    (hm : n.factorial + 1 = m ^ 2) :
    ((m - 1).factorization 2 = 1 ∧
      (m + 1).factorization 2 + 1 = n.factorial.factorization 2) ∨
    ((m + 1).factorization 2 = 1 ∧
      (m - 1).factorization 2 + 1 = n.factorial.factorization 2) := by
  obtain ⟨a, ha, rfl, hf⟩ := half_factorization hn hm
  have ha0 : a ≠ 0 := by omega
  have hb0 : a + 1 ≠ 0 := by omega
  have hleft : 2 * a + 1 - 1 = 2 * a := by omega
  have hright : 2 * a + 1 + 1 = 2 * (a + 1) := by ring
  have hv : n.factorial.factorization 2 =
      2 + a.factorization 2 + (a + 1).factorization 2 := by
    rw [hf]
    have h4 : (4 : ℕ).factorization 2 = 2 := by
      convert Nat.factorization_pow_self (p := 2) (n := 2) Nat.prime_two using 1 <;> norm_num
    simp only [Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0)
      (mul_ne_zero ha0 hb0), Nat.factorization_mul ha0 hb0,
      Finsupp.add_apply, h4]
    omega
  have hl : (2 * a).factorization 2 = 1 + a.factorization 2 := by
    simp [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) ha0,
      Nat.prime_two.factorization]
  have hr : (2 * (a + 1)).factorization 2 = 1 + (a + 1).factorization 2 := by
    simp [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hb0,
      Nat.prime_two.factorization]
  have hz : a.factorization 2 = 0 ∨ (a + 1).factorization 2 = 0 := by
    by_cases h : 2 ∣ a
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      omega
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)
  rw [hleft, hright, hl, hr]
  omega

theorem odd_unitary_divisor_criterion (n : ℕ) (hn : 4 ≤ n) :
    (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔
      ∃ d ∈ (n.factorial / 4).divisors,
        ¬ 2 ∣ d ∧ Nat.Coprime d ((n.factorial / 4) / d) ∧
        ((n.factorial / 4) / d).factorization 2 =
          (n.factorial / 4).factorization 2 ∧
        (d + 1 = (n.factorial / 4) / d ∨ (n.factorial / 4) / d + 1 = d) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨a, ha, _, hf⟩ := half_factorization hn hm
    have hq : n.factorial / 4 = a * (a + 1) := by omega
    have hpos : n.factorial / 4 ≠ 0 := by rw [hq]; positivity
    have hab : Nat.Coprime a (a + 1) := by simp
    have hv : (n.factorial / 4).factorization 2 =
        a.factorization 2 + (a + 1).factorization 2 := by
      rw [hq, Nat.factorization_mul (by omega : a ≠ 0) (by omega : a + 1 ≠ 0)]
      rfl
    by_cases he : 2 ∣ a
    · have hd : (n.factorial / 4) / (a + 1) = a := by
        rw [hq, Nat.mul_div_cancel _ (by omega : 0 < a + 1)]
      have ho : ¬ 2 ∣ a + 1 := by omega
      have hz := Nat.factorization_eq_zero_of_not_dvd ho
      refine ⟨a + 1, Nat.mem_divisors.mpr ⟨⟨a, by rw [hq]; ring⟩, hpos⟩,
        ho, ?_, ?_, Or.inr ?_⟩
      · rw [hd]; exact hab.symm
      · rw [hd]; omega
      · rw [hd]
    · have hd : (n.factorial / 4) / a = a + 1 := by
        rw [hq, Nat.mul_div_cancel_left _ ha]
      have hz := Nat.factorization_eq_zero_of_not_dvd he
      refine ⟨a, Nat.mem_divisors.mpr ⟨⟨a + 1, hq⟩, hpos⟩,
        he, ?_, ?_, Or.inl ?_⟩
      · rw [hd]; exact hab
      · rw [hd]; omega
      · rw [hd]
  · rintro ⟨d, hd, _, _, _, he⟩
    have hprod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hfour := Nat.mul_div_cancel' (Nat.dvd_factorial (by decide : 0 < 4) hn)
    refine ⟨d + (n.factorial / 4) / d, ?_⟩
    rcases he with he | he <;> nlinarith

end Erdos398.BrownFactorization
