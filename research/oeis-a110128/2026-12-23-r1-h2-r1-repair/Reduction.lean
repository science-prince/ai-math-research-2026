import OMAReductions.R_oeis_a110128_R1

/-!
This reformulates the two parts of the interpolation reduction without adding global
definitions.  H1 is the one-dimensional kernel assertion; H2 asks for a single
nonzero fitting operator with the propagation property.  The coefficients of such
an operator can be given when H2 is proved, rather than in the two statements.
Credit for the original order-33 finite interpolation strategy: @Mapika.
-/

namespace OMA.R_oeis_a110128_R1_H2_R1

open OMA.S_oeis_a110128

/-- All nonzero fits are proportional. -/
def H1 : Prop :=
  ∀ q z : Fin 34 → Fin 11 → ℚ, (∃ j d, q j d ≠ 0) → (∃ j d, z j d ≠ 0) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 374 →
      (∑ j : Fin 34, (∑ d : Fin 11, q j d * (n : ℚ) ^ (d : ℕ)) * (a (n + j) : ℚ)) = 0) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 374 →
      (∑ j : Fin 34, (∑ d : Fin 11, z j d * (n : ℚ) ^ (d : ℕ)) * (a (n + j) : ℚ)) = 0) →
    ∃ c : ℚ, c ≠ 0 ∧ ∀ j d, q j d = c * z j d

/-- One nonzero fitting operator has exact window propagation. -/
def H2 : Prop :=
  ∃ z : Fin 34 → Fin 11 → ℚ, (∃ j d, z j d ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 374 →
      (∑ j : Fin 34, (∑ d : Fin 11, z j d * (n : ℚ) ^ (d : ℕ)) * (a (n + j) : ℚ)) = 0) ∧
    (∀ (n : ℕ) (x : ℕ → ℤ), 1 ≤ n →
      (∀ i : ℕ, i < 9 →
        (∑ j ∈ Finset.range 25, coefficient j (n + i) * x (n + i + j)) = 0) →
      (∑ j : Fin 34, (∑ d : Fin 11, z j d * (n : ℚ) ^ (d : ℕ)) * (x (n + j) : ℚ)) = 0 →
      (∑ j ∈ Finset.range 25, coefficient j (n + 9) * x (n + 9 + j)) = 0)

theorem main : H1 → H2 → OMA.R_oeis_a110128_R1.H2 := by
  intro hUnique hCandidate q hq hfit n x hn hx hq0
  obtain ⟨z, hz, hzfit, hzstep⟩ := hCandidate
  obtain ⟨c, hc, heq⟩ := hUnique q z hq hz hfit hzfit
  apply hzstep n x hn hx
  have hs : (∑ j : Fin 34, (∑ d : Fin 11, q j d * (n : ℚ) ^ (d : ℕ)) * (x (n + j) : ℚ)) =
      c * (∑ j : Fin 34, (∑ d : Fin 11, z j d * (n : ℚ) ^ (d : ℕ)) * (x (n + j) : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [heq j d, mul_assoc]
  rw [hs] at hq0
  exact (mul_eq_zero.mp hq0).resolve_left hc

end OMA.R_oeis_a110128_R1_H2_R1
