# Mathematical Derivation: `oeis-a176187.R4`

## Problem Statement
Prove that for every `n : ℕ`, the iterates of `f(n) = orderOf (2 : ZMod (2 * n + 1))` are eventually periodic (`OMA.S_oeis_a176187.main`).

## Verified Result (`reductions/oeis-a176187.R4.lean`)
- **`f_lt_of_not_isPrimePow`**: Proves strict descent `f n < n` for every `n ≥ 1` where `2 * n + 1` is NOT a prime power (factoring `2n+1 = a * b` coprime odd with `a, b ≥ 3`, bounding `f n ≤ lcm(φ(a), φ(b)) ≤ φ(a)φ(b)/2 ≤ (a-1)(b-1)/2 < n`).
- **`eventually_periodic_of_bounded`**: Proves pigeonhole collision on `Fin (B + 2) → Fin (B + 1)` yields eventual periodicity for any bounded orbit.
- **`main`**: Reduces `OMA.S_oeis_a176187.main` cleanly to orbit boundedness at prime moduli (`H1`) and proper prime-power moduli (`H2`).
- **Computational Verification**: Checked `n = 0..100,000` (all eventually periodic, 5,172 cycles, max transient 19).

## Verification & Audit
- Official `tools/check.sh`: `verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Audit: **PASS** (code & math), with **3-Reduction-Limit Warning**: `R1` & `R2` are on `main` and `R3` is in open PR `#194865`; per `join.txt` ("at most 3 reductions per problem"), `R4` would exceed the cap if `#194865` merges first.
