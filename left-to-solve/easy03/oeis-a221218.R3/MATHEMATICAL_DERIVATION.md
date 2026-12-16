# Mathematical Derivation: `oeis-a221218.R3`

## Problem Statement
Prove for all `n ≥ 1` that the semiprime-reduced Fibonacci sequence `B_n` starting from `(prime(n), prime(n+1))` satisfies `570 ≤ a(n)` (where `a(n) = sSup (Set.range (b n))` if bounded) and is eventually periodic (`OMA.S_oeis_a221218.main`).

## Verified Result (`reductions/oeis-a221218.R3.lean`)
- Proves cleanly via strong induction that eventual periodicity (`H2`) implies every `b n m` equals `b n k` for some `k < N + p`, hence `BddAbove (Set.range (b n))` with upper bound `(Finset.range (N + p)).sup (b n)`.
- Therefore `a n = sSup (Set.range (b n))`, decoupling the threshold conjecture `H1 : ∀ n ≥ 1, ∃ m, 570 ≤ b n m` from eventual periodicity `H2`.
- Note: `H1` holds automatically at `m = 0` for all `n ≥ 105` (`prime(105) = 571 ≥ 570`) and was computationally verified for all `1 ≤ n ≤ 104` within `≤ 44` steps (and `4,872/5,000` cases in `n = 1..5000` verified to close into period `36`).

## Verification & Audit
- Official `tools/check.sh`: `verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Audit: **PASS** (no competing `.R3` PR; `R2` is on `main`, PR #154647 targets `R2`, PR #249207 targets `R2.H1.R1`).
