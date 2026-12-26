# Mathematical Derivation: `oeis-a271863.R4`

## Problem Statement (`OMA.S_oeis_a271863.main`)
For the OEIS A271863 permutation conjecture, `a : ℕ → ℕ` is defined by iteratively reversing the first `a(reversalIndex n)` entries of an arrangement of positive integers and reading off the diagonal entry `a n = arrangement n n`. The conjecture asks to prove that `a` is a bijection from `ℕ` onto `{m : ℕ | m > 0}`.

## Unconditionally Proved Structure in `R4`
1. **Injectivity and Positivity (`a_inj`, `a_pos`)**: Every entry `a n` is strictly positive and distinct from all prior entries `a k` (`k < n`).
2. **Distance-to-Frontier Orbit (`frontier_orbit`)**: If any `m > 0` is missed by `a`, then at every step `n`, `m` sits at a strictly positive distance `d n > 0` ahead of the frontier (`arrangement n (n + d n) = m`), evolving via the exact deterministic recurrence:
   `d (n + 1) = if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1`.
3. **Forced Excursions (`forced_excursions`)**: Combining `H1` (a `√n` upper bound on the diagonal excess `a n ≤ n + C * √n + C`) with the injectivity / pigeonhole lower bound forces any missed value's orbit `d` to experience arbitrarily large excursions along triangular checkpoints `T r = r * (r + 1) / 2`.

## Remaining Hypotheses (`H1`, `H2`)
- **`H1`**: `∃ C : ℕ, ∀ n : ℕ, a n ≤ n + C * Nat.sqrt n + C` (sublinear `O(√n)` diagonal excess).
- **`H2`**: Assuming `H1`, every strictly positive orbit of the distance-to-frontier recurrence is bounded along triangular checkpoints `r * (r + 1) / 2`.

Together, `H1` and `H2` contradict `forced_excursions`, proving surjectivity and hence `OMA.S_oeis_a271863.main`. Distinct from `R1` (conjunction split) and `R3` (column pullback density bounds).
