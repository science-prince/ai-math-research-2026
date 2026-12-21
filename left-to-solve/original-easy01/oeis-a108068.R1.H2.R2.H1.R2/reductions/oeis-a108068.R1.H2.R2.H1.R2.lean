import OMAReductions.R_oeis_a108068_R1_H2_R2

-- Reduction: oeis-a108068.R1.H2.R2.H1.R2
-- Reconstructs the factorial-product chain from the two adjacent binomial equalities:
--   H1: Converse of `binomial_step` (provable from `Nat.ascFactorial_eq_factorial_mul_choose`)
--   H2: No factorial k! has two distinct nontrivial 2-factorial representations

namespace OMA.R_oeis_a108068_R1_H2_R2_H1_R2

def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < c → c ≤ d → d < b → b - d < c - a →
    b.choose (b - d) = (b - d + 1).ascFactorial (c - a - (b - d)) * c.choose (c - a) →
    a.factorial * b.factorial = c.factorial * d.factorial

def H2 : Prop :=
  ∀ a₁ b₁ a₂ b₂ k : ℕ, 1 < a₁ → a₁ < a₂ → a₂ ≤ b₂ → b₂ < b₁ → b₁ < k →
    a₁.factorial * b₁.factorial = k.factorial →
    a₂.factorial * b₂.factorial = k.factorial → False

theorem main : H1 → H2 → OMA.R_oeis_a108068_R1_H2_R2.H1 := by
  intro h1 h2 A B hA hB hA0 hAB hlinks _
  by_contra hall
  push Not at hall
  have hlt01 : (0 : Fin 3) < 1 := by decide
  have hlt12 : (1 : Fin 3) < 2 := by decide
  have hl01 := hlinks 0 1 hlt01
  have hl12 := hlinks 1 2 hlt12
  have h01_eq : (A 0).factorial * (B 0).factorial = (A 1).factorial * (B 1).factorial :=
    h1 (A 0) (B 0) (A 1) (B 1) (by omega) (hA hlt01) (hAB 1) (hB hlt01) (by omega) (not_ne_iff.mp (hall 0))
  have h12_eq : (A 1).factorial * (B 1).factorial = (A 2).factorial * (B 2).factorial :=
    h1 (A 1) (B 1) (A 2) (B 2) (by have := hA hlt01; omega)
      (hA hlt12) (hAB 2) (hB hlt12) (by omega) (not_ne_iff.mp (hall 1))
  have heq1 : (A 1).factorial * (B 1).factorial = (B 0).factorial := by
    rw [hA0, Nat.factorial_one, one_mul] at h01_eq
    exact h01_eq.symm
  have heq2 : (A 2).factorial * (B 2).factorial = (B 0).factorial :=
    h12_eq.symm.trans heq1
  exact h2 (A 1) (B 1) (A 2) (B 2) (B 0)
    (by have := hA hlt01; omega) (hA hlt12) (hAB 2) (hB hlt12) (hB hlt01) heq1 heq2

end OMA.R_oeis_a108068_R1_H2_R2_H1_R2
