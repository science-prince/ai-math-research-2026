# Cubic power-order simplification and strict Lean algebra

The [paper module](CubicIntegralOrderWithoutIdeals.md) removes number-field ideals, local valuations and the unit theorem from the determinant proof. Its integer-coordinate algebra is verified in [CubicOrderCore.lean](CubicOrderCore.lean); see [actual replay stdout](CubicOrderCore-Actual.log).

Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), native executable. Only Lean.Elab.Tactic.Grind imported; no Mathlib or official checker used.

    TIMEFORMAT='lean_elapsed=%R seconds'; time (timeout --kill-after=2s 110s lean --stdin < CubicOrderCore.lean)

Actual EXIT 0, elapsed 17.557 s. The 23 audited declarations list only propext, Classical.choice and Quot.sound, some a strict subset. No sorry, native_decide, added axiom or stub. Exact SHA-256 source / raw stdout+timing:

    f1a8bb3ae843e4be629265c96cd0a938de64f20674b7207e53a23b5d69be6a3c
    a2c52df37263418b97f58e4456462e09892ae0d1ca57663ddf778ce04127b563

This checks integer triple algebra, matrix multiplication, norm multiplicativity, adjugate, difference of powers, the arithmetic integral-unit witness and its inverse/residues, and the norm value of a cleared denominator. The embedding/field bridge, analytic determinant and whole modular sieve are not checked in this Lean file.
