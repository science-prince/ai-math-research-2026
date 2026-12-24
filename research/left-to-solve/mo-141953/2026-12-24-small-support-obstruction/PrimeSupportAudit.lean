
import Init
namespace PrimeSupportAudit

theorem square_mod_eight {x : Nat} (h : x % 4 = 1) : x ^ 2 % 8 = 1 := by
  have hm : x % 8 % 4 = x % 4 := by omega
  have h8 : x % 8 = 1 ∨ x % 8 = 5 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h8 | h8
  · rw [h8] <;> decide
  · rw [h8] <;> decide

theorem square_gap_divisible {m n : Nat} (h : n ≤ m) (hm : m % 4 = 1) (hn : n % 4 = 1) :
    8 ∣ m ^ 2 - n ^ 2 := by
  have ha := square_mod_eight hm
  have hb := square_mod_eight hn
  have hsq : n ^ 2 ≤ m ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul h h
  omega

theorem odd_prime_half_fixtures :
    (5 ^ 4 + 1 : Nat) = 2 * 313 ∧
    (17 ^ 4 + 1 : Nat) = 2 * 41761 ∧
    (5 ^ 6 + 1 : Nat) = 2 * 13 * 601 ∧
    (5 ^ 8 + 1 : Nat) = 2 * 17 * 11489 ∧
    (17 ^ 6 - 1 : Nat) = 2 ^ 5 * 3 ^ 3 * 7 * 13 * 307 ∧
    (17 ^ 8 - 1 : Nat) = 2 ^ 7 * 3 ^ 2 * 5 * 29 * 41761 ∧
    (17 ^ 8 + 1 : Nat) = 2 * 18913 * 184417 := by decide

theorem distinguishing_fixtures :
    (157 : Nat) ∣ 313 ^ 2 - 1 ∧ ¬ (157 : Nat) ∣ 5 ^ 4 - 1 ∧
    (7 : Nat) ∣ 41761 ^ 2 - 1 ∧ ¬ (7 : Nat) ∣ 17 ^ 4 - 1 ∧
    (31 : Nat) ∣ 5 ^ 6 - 1 ∧ ¬ (31 : Nat) ∣ 13 ^ 2 - 1 ∧
    (5 : Nat) ∣ 601 ^ 2 - 1 ∧ ¬ (5 : Nat) ∣ 5 ^ 6 - 1 ∧
    (5 : Nat) ∣ 29 ^ 2 - 1 ∧ 17 ^ 2 % 5 = 4 ∧
    (13 : Nat) ∣ 5 ^ 8 - 1 ∧ ¬ (13 : Nat) ∣ 17 ^ 2 - 1 ∧
    (313 : Nat) ∣ 5 ^ 8 - 1 ∧ ¬ (313 : Nat) ∣ 17 ^ 6 - 1 ∧
    (5 : Nat) ∣ 11489 ^ 2 - 1 ∧ ¬ (5 : Nat) ∣ 5 ^ 8 - 1 := by decide

theorem nontrivial_cofactor_bound {p k t : Nat} (ht : 3 ≤ t)
    (hk : t - 1 ≤ k) (he : p * k + 2 * t = 2 * t * t + 1) :
    p ≤ 2 * t := by
  by_cases h : p ≤ 2 * t
  · exact h
  · have pp : 2 * t + 1 ≤ p := by omega
    have hb := Nat.mul_le_mul pp hk
    have hu : t - 1 + 1 = t := by omega
    have hd : (2 * t + 1) * (t - 1) + (2 * t + 1) = (2 * t + 1) * t := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hu]
    have hd' : (2 * t + 1) * t = 2 * t * t + t := by
      rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.add_le_add_right hb (2 * t + 1)
    rw [hd, hd'] at h
    have he' : p * k + (2 * t + 1) = 2 * t * t + 2 := by omega
    rw [he'] at h
    omega

theorem odd_p_modulus_candidate {p t : Nat}
    (hmin : t - 1 ≤ p) (hmax : p ≤ 2 * t)
    (ht : 3 ≤ t) (htodd : t % 2 = 1) (hpodd : p % 2 = 1)
    (hpm : p % t = 1 ∨ p % t = t - 1) : p = 2 * t - 1 := by
  have hh : p = p / t * t + p % t := (Nat.div_add_mod' p t).symm
  have h3 : p / t < 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have h0 : 0 ≤ p / t := Nat.zero_le _
  have hh' : p / t = 0 ∨ p / t = 1 ∨ p / t = 2 := by omega
  rcases hh' with h0 | h1 | h2
  · rw [h0, Nat.zero_mul, Nat.zero_add] at hh
    omega
  · rw [h1, Nat.one_mul] at hh
    omega
  · rw [h2] at hh
    omega

theorem mixed_cofactor_algebra {u v R S t : Int}
    (ht : t ≠ 0) (hRS : R * S = 2 * t - 1)
    (hp : (u * t + R) * (v * t - S) = 2 * t * t - 2 * t + 1) :
    (u * v - 2) * t = u * S - v * R := by
  have h : t * ((u * v - 2) * t - (u * S - v * R)) = 0 := by grind
  have he : (u * v - 2) * t - (u * S - v * R) = 0 := by
    rcases Int.mul_eq_zero.mp h with h | h
    · exact (ht h).elim
    · exact h
  omega

#print axioms square_mod_eight
#print axioms square_gap_divisible
#print axioms odd_prime_half_fixtures
#print axioms distinguishing_fixtures
#print axioms nontrivial_cofactor_bound
#print axioms odd_p_modulus_candidate
#print axioms mixed_cofactor_algebra
end PrimeSupportAudit
