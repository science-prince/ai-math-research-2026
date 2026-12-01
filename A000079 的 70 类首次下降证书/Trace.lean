import OMAStatements.S_oeis_a000079

open OMA.S_oeis_a000079

namespace OMA.HailstoneCertificate

/-- Symbolic iteration of an affine family. An odd coefficient means that the
next parity is not uniform across the family, so the certificate stops. -/
def trace : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
    if a % 2 = 0 then
      if b % 2 = 0 then trace k (a / 2) (b / 2)
      else trace k (3 * a) (3 * b + 1)
    else none

/-- Every successful trace is an exact identity for every member of the family. -/
theorem trace_sound (k a b A B : ℕ) (h : trace k a b = some (A, B)) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) = A * t + B := by
  induction k generalizing a b with
  | zero =>
      simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ k ih =>
      by_cases ha : a % 2 = 0
      · have hm : a * t = 2 * ((a / 2) * t) := by
          have he : a = 2 * (a / 2) := by omega
          conv_lhs => rw [he]
          ring
        by_cases hb : b % 2 = 0
        · simp only [trace, if_pos ha, if_pos hb] at h
          have hs : hailstoneStep (a * t + b) = (a / 2) * t + b / 2 := by
            unfold hailstoneStep
            rw [if_pos (by omega)]
            omega
          rw [Function.iterate_succ_apply, hs]
          exact ih (a / 2) (b / 2) h
        · simp only [trace, if_pos ha, if_neg hb] at h
          have hs : hailstoneStep (a * t + b) = (3 * a) * t + (3 * b + 1) := by
            unfold hailstoneStep
            rw [if_neg (by omega)]
            ring
          rw [Function.iterate_succ_apply, hs]
          exact ih (3 * a) (3 * b + 1) h
      · simp only [trace, if_neg ha, reduceCtorEq] at h

theorem trace_descent (k a b A B t : ℕ) (h : trace k a b = some (A, B))
    (ha : A ≤ a) (hb : B < b) : hailstoneStep^[k] (a * t + b) < a * t + b := by
  rw [trace_sound k a b A B h t]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t ha) hb

end OMA.HailstoneCertificate
