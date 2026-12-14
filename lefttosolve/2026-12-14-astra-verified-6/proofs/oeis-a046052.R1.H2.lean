import OMAReductions.R_oeis_a046052_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Shorter proof of the finite lower bound first proved in PR #258817.
open ArithmeticFunction

-- F₅ splits into two nonunits. No primality test is needed for either.
theorem OMA.solution : OMA.R_oeis_a046052_R1.H2 := by
  change 1 + 1 ≤ cardFactors (641 * 6700417)
  rw [cardFactors_mul (by decide) (by decide)]
  apply Nat.add_le_add <;> exact cardFactors_pos_iff_one_lt.2 (by decide)
