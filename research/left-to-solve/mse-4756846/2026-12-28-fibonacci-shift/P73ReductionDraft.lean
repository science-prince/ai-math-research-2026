import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Split off the explicit candidate for exponent 73 discovered at index 743.
The candidate has 11,170 digits. Independent integer constructions agree,
and it passed probable-prime tests; no primality certificate is claimed here.
H1 is the open primality claim, H2 is the remaining three-case existence claim.

The proof is the same elementary witness split as the preceding p=67
reduction by @bigdegenenergy.
-/

namespace OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- Exact candidate primality at exponent 73 and index 743. -/
def H1 : Prop :=
  ((Nat.fib 743 ^ 73 + Nat.fib 744 ^ 73) / (Nat.fib 743 + Nat.fib 744)).Prime

/-- Prime-quotient witnesses at the three remaining exponents. -/
def H2 : Prop := ∀ p ∈ ([53, 107, 113] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

theorem main : H1 → H2 → OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h2 53 (by decide)
  · exact ⟨743, by decide, h1⟩
  · exact h2 107 (by decide)
  · exact h2 113 (by decide)

end OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
