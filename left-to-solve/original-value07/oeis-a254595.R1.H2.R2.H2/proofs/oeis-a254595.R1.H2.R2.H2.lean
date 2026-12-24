import OMAReductions.R_oeis_a254595_R1_H2_R2
import Mathlib

/-!
Proof of `oeis-a254595.R1.H2.R2.H2`: local mod-13 obstruction on the binary boundary
`6a^2 + b^2 = 24m + 7` when `m % 13 = 10` and `m % 169 ≠ 49`.
-/

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2.H2 := by
  intro m hm13 hm169
  have hemp :
      {p : ℕ × ℕ | p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧ 6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8} = ∅ := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, heq⟩
    have hmod13 : (6 * (a % 13) ^ 2 + (b % 13) ^ 2) % 13 = 0 := by
      have h1 : (6 * a ^ 2 + b ^ 2) % 13 = (24 * m + 7) % 13 := by omega
      have h2 : (6 * a ^ 2 + b ^ 2) % 13 = (6 * (a % 13) ^ 2 + (b % 13) ^ 2) % 13 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      omega
    have ha13 : a % 13 = 0 := by
      have ha_lt : a % 13 < 13 := Nat.mod_lt a (by norm_num)
      have hb_lt : b % 13 < 13 := Nat.mod_lt b (by norm_num)
      interval_cases (a % 13) <;> interval_cases (b % 13) <;> try (norm_num at hmod13) <;> rfl
    have hb13 : b % 13 = 0 := by
      have hb_lt : b % 13 < 13 := Nat.mod_lt b (by norm_num)
      rw [ha13] at hmod13
      interval_cases (b % 13) <;> try (norm_num at hmod13) <;> rfl
    obtain ⟨a', ha'⟩ := Nat.dvd_of_mod_eq_zero ha13
    obtain ⟨b', hb'⟩ := Nat.dvd_of_mod_eq_zero hb13
    rw [ha', hb'] at heq
    have h169 : (24 * m + 7) % 169 = 0 := by
      have hrew : 6 * (13 * a') ^ 2 + (13 * b') ^ 2 = 169 * (6 * a' ^ 2 + b' ^ 2) := by ring
      omega
    omega
  rw [hemp, Set.ncard_empty]
