import FormalConjectures.Wikipedia.SierpinskiNumber

/-! A finite, reusable covering-congruence certificate.
The coefficient 271129 is a classical example. No minimality is asserted. -/

namespace SierpinskiNumber.CoverCertificate

/-- A divisor, a period of the base modulo it, and an exponent residue. -/
structure Row where
  divisor : ℕ
  period : ℕ
  residue : ℕ
  deriving DecidableEq, Repr

/-- A row certifies a proper divisor of `k * b^n + 1` for one exponent class. -/
def Row.Valid (b k : ℕ) (c : Row) : Prop :=
  1 < c.divisor ∧ c.divisor ≤ k ∧ 0 < c.period ∧ c.residue < c.period ∧
    b ^ c.period ≡ 1 [MOD c.divisor] ∧ c.divisor ∣ k * b ^ c.residue + 1

instance rowValidDecidable (b k : ℕ) (c : Row) : Decidable (c.Valid b k) := by
  unfold Row.Valid
  infer_instance

/-- All obligations are finite: arithmetic for each row and coverage of `Fin L`. -/
def Valid (b k L : ℕ) (rows : List Row) : Prop :=
  0 < L ∧
    (∀ c ∈ rows, c.Valid b k ∧ c.period ∣ L) ∧
    ∀ t : Fin L, ∃ c ∈ rows, t.val % c.period = c.residue

instance validDecidable (b k L : ℕ) (rows : List Row) : Decidable (Valid b k L rows) := by
  unfold Valid
  infer_instance

theorem row_dvd {b k n : ℕ} {c : Row} (hc : c.Valid b k)
    (hn : n % c.period = c.residue) : c.divisor ∣ k * b ^ n + 1 := by
  have he : b ^ n ≡ b ^ (n % c.period) [MOD c.divisor] := by
    conv_lhs => rw [← Nat.div_add_mod n c.period, pow_add, pow_mul]
    simpa using (hc.2.2.2.2.1.pow (n / c.period)).mul_right (b ^ (n % c.period))
  rw [hn] at he
  exact Nat.modEq_zero_iff_dvd.mp
    (((he.mul_left k).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hc.2.2.2.2.2))

/-- A finite certificate produces an explicit proper divisor at every exponent. -/
theorem covers_all {b k L : ℕ} {rows : List Row} (h : Valid b k L rows) (n : ℕ) :
    ∃ c ∈ rows, 1 < c.divisor ∧ c.divisor ≤ k ∧ c.divisor ∣ k * b ^ n + 1 := by
  obtain ⟨c, hc, hr⟩ := h.2.2 ⟨n % L, Nat.mod_lt n h.1⟩
  obtain ⟨hv, hm⟩ := h.2.1 c hc
  refine ⟨c, hc, hv.1, hv.2.1, row_dvd hv ?_⟩
  exact (Nat.mod_mod_of_dvd n hm).symm.trans hr

/-- Covering by proper divisors proves compositeness for any positive base. -/
theorem composite {b k L : ℕ} {rows : List Row} (hb : 0 < b)
    (h : Valid b k L rows) (n : ℕ) : (k * b ^ n + 1).Composite := by
  obtain ⟨c, _, hd, hk, hdiv⟩ := covers_all h n
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b hb
  have hlt : c.divisor < k * b ^ n + 1 := by nlinarith
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt hdiv (by omega) hlt⟩

/-- A reusable finite certificate criterion for Sierpiński numbers. -/
theorem isSierpinskiNumber {k L : ℕ} {rows : List Row} (hk : ¬ 2 ∣ k)
    (h : Valid 2 k L rows) : Nat.IsSierpinskiNumber k :=
  ⟨hk, composite (by decide) h⟩

/-- Certificates transfer to a larger coefficient with the same residues at every divisor. -/
theorem change_coefficient {b k k' L : ℕ} {rows : List Row}
    (h : Valid b k L rows) (hkk : k ≤ k')
    (he : ∀ c ∈ rows, k' ≡ k [MOD c.divisor]) : Valid b k' L rows := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro c hc
  obtain ⟨⟨hd, hk, hm, hr, hp, hdiv⟩, hL⟩ := h.2.1 c hc
  refine ⟨⟨hd, hk.trans hkk, hm, hr, hp, ?_⟩, hL⟩
  exact Nat.modEq_zero_iff_dvd.mp
    ((((he c hc).mul_right (b ^ c.residue)).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hdiv))

/-- Every nonnegative shift by a common multiple of the covering divisors preserves validity. -/
theorem progression {b k L M : ℕ} {rows : List Row} (h : Valid b k L rows)
    (hM : ∀ c ∈ rows, c.divisor ∣ M) (t : ℕ) : Valid b (k + M * t) L rows := by
  apply change_coefficient h (by omega)
  intro c hc
  have hm : M ≡ 0 [MOD c.divisor] := Nat.modEq_zero_iff_dvd.mpr (hM c hc)
  simpa using (hm.mul_right t).add_left k

/-- Independently enumerated exponent congruences for the classical coefficient 271129. -/
def rows271129 : List Row :=
  [⟨3, 2, 1⟩, ⟨5, 4, 0⟩, ⟨7, 3, 2⟩, ⟨13, 12, 6⟩, ⟨17, 8, 6⟩, ⟨241, 24, 10⟩]

theorem certificate271129 : Valid 2 271129 24 rows271129 := by
  decide

/-- Complete certificate for all natural exponents, including zero. -/
theorem prime_sierpinski_271129 : Nat.IsSierpinskiNumber 271129 ∧ Nat.Prime 271129 := by
  exact ⟨isSierpinskiNumber (by decide) certificate271129, by norm_num⟩

theorem composite271129 (n : ℕ) : (271129 * 2 ^ n + 1).Composite :=
  prime_sierpinski_271129.1.2 n

/-- An infinite arithmetic progression certified by the same six exponent classes. -/
theorem sierpinski_progression (t : ℕ) :
    Nat.IsSierpinskiNumber (271129 + 11184810 * t) := by
  apply isSierpinskiNumber (by omega)
  apply progression certificate271129
  decide

end SierpinskiNumber.CoverCertificate
