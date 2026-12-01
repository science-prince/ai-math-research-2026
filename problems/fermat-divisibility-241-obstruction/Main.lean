import Mathlib

/-
An independent partial result for OEIS A000215's divisibility characterization.
This file does not prove the parent conjecture or its complete residual H3.
Author: science-prince (WZMStudio), with a Codex research agent, 2026-12-01.
-/

namespace OMA.A000215_Residual241

private theorem pow_period (a m q n : ℕ) (h : Nat.ModEq q (a ^ m) 1) :
    Nat.ModEq q (a ^ n) (a ^ (n % m)) := by
  calc
    a ^ n = a ^ (n % m + m * (n / m)) := by rw [Nat.mod_add_div]
    _ = a ^ (n % m) * (a ^ m) ^ (n / m) := by rw [pow_add, pow_mul]
    _ ≡ a ^ (n % m) * 1 ^ (n / m) [MOD q] :=
      (Nat.ModEq.refl _).mul (h.pow _)
    _ = a ^ (n % m) := by simp

private theorem divisor_obstruction (x q : ℕ)
    (hf : Nat.ModEq q (x ^ 4) 1) (hp : ¬ Nat.ModEq q (2 ^ x) 1) :
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1) := by
  intro h
  have hd : q ∣ 2 ^ x - 1 := hf.symm.dvd'.trans h
  exact hp ((Nat.modEq_iff_dvd' (Nat.one_le_pow x 2 (by decide))).2 hd).symm

private theorem fourth_power (q m k r : ℕ)
    (hp : Nat.ModEq q ((241 ^ 4) ^ m) 1) (hk : k % m = r) :
    Nat.ModEq q ((16 * 241 ^ k) ^ 4) (16 ^ 4 * (241 ^ 4) ^ r) := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 4, pow_mul]
  exact (pow_period (241 ^ 4) m q k hp |>.trans (by rw [hk])).mul_left _

/-- The modulus 7 excludes every exponent congruent to 1 modulo 3. -/
theorem exclude_mod_three (k : ℕ) (hk : k % 3 = 1) :
    ¬ ((16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1) := by
  apply divisor_obstruction _ 7
  · exact (fourth_power 7 3 k 1 (by norm_num [Nat.ModEq]) hk).trans
      (by norm_num [Nat.ModEq])
  · have he : (16 * 241 ^ k) % 3 = 1 := by
      norm_num [Nat.mul_mod, Nat.pow_mod]
    have hp := pow_period 2 3 7 (16 * 241 ^ k) (by norm_num [Nat.ModEq])
    rw [he] at hp
    intro h
    have bad := hp.symm.trans h
    norm_num [Nat.ModEq] at bad

/-- The modulus 41 excludes every exponent congruent to 3 modulo 5. -/
theorem exclude_mod_five (k : ℕ) (hk : k % 5 = 3) :
    ¬ ((16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1) := by
  apply divisor_obstruction _ 41
  · exact (fourth_power 41 5 k 3 (by norm_num [Nat.ModEq]) hk).trans
      (by norm_num [Nat.ModEq])
  · have he : (16 * 241 ^ k) % 20 = 16 := by
      norm_num [Nat.mul_mod, Nat.pow_mod]
    have hp := pow_period 2 20 41 (16 * 241 ^ k) (by norm_num [Nat.ModEq])
    rw [he] at hp
    intro h
    have bad := hp.symm.trans h
    norm_num [Nat.ModEq] at bad

/-- The modulus 29 excludes every exponent congruent to 1 modulo 7. -/
theorem exclude_mod_seven (k : ℕ) (hk : k % 7 = 1) :
    ¬ ((16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1) := by
  apply divisor_obstruction _ 29
  · exact (fourth_power 29 7 k 1 (by norm_num [Nat.ModEq]) hk).trans
      (by norm_num [Nat.ModEq])
  · have he := (pow_period 241 6 28 k (by norm_num [Nat.ModEq])).mul_left 16
    have hp := pow_period 2 28 29 (16 * 241 ^ k) (by norm_num [Nat.ModEq])
    change (16 * 241 ^ k) % 28 = (16 * 241 ^ (k % 6)) % 28 at he
    rw [he] at hp
    intro h
    have bad := hp.symm.trans h
    have hr := Nat.mod_lt k (by norm_num : 0 < 6)
    interval_cases hcase : k % 6 <;> norm_num [Nat.ModEq, hcase] at bad

/-- A necessary condition for the remaining `16 * 241^k` family.
It is only a partial result: the parent Fermat-number conjecture remains open. -/
theorem necessary_congruences (k : ℕ)
    (h : (16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1) :
    k % 3 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 7 ≠ 1 := by
  exact ⟨fun hk => exclude_mod_three k hk h,
    fun hk => exclude_mod_five k hk h, fun hk => exclude_mod_seven k hk h⟩

/-- A direct exclusion statement for all exponents in the three classes. -/
theorem excluded_classes (k : ℕ) (hk : k % 3 = 1 ∨ k % 5 = 3 ∨ k % 7 = 1) :
    ¬ ((16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1) := by
  rcases hk with h | h | h
  · exact exclude_mod_three k h
  · exact exclude_mod_five k h
  · exact exclude_mod_seven k h

/-- The pre-existing class `k = 1 (mod 4)` occupies 105 classes modulo 420. -/
theorem original_residue_count :
    ((Finset.range 420).filter fun k => k % 4 = 1).card = 105 := by
  decide +kernel

/-- Exactly 48 of those 105 residue classes pass these three necessary tests. -/
theorem remaining_residue_count :
    ((Finset.range 420).filter fun k =>
      k % 4 = 1 ∧ k % 3 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 7 ≠ 1).card = 48 := by
  decide +kernel

/-- The tests depend only on the residue of the exponent modulo 420. -/
theorem residue_period (k : ℕ) :
    (k % 4 = 1 ∧ k % 3 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 7 ≠ 1) ↔
    ((k % 420) % 4 = 1 ∧ (k % 420) % 3 ≠ 1 ∧
      (k % 420) % 5 ≠ 3 ∧ (k % 420) % 7 ≠ 1) := by
  simp [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 420),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 420),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 420),
    Nat.mod_mod_of_dvd k (by decide : 7 ∣ 420)]

end OMA.A000215_Residual241
