# Division-free fourth-moment bounds for actual injective columns

Exact context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. Two accepted mathematical modules
toward the [alternative 750³ proof](../20261231-cubic-fourth-moment-750/).
No new analytic cutoff, finite q interval, or official result was
checked by these modules.

Let W=(R−1)m+(S−1); the grid entry is
z=m(2r+1−R)+(2w+1−S). Under R≥44 and 1≤S≤m, actual Init Lean checks:

1. `rectangular_width_bound`:
   `3750 Σ_full z^4 ≤ 821 R S W^4`.
2. `actual_cols_normalized_fourth` for the same injective
   `cols : Fin N → Fin R × Fin S` shape used by the determinant:
   if `100 R S ≤103 N` then `500 Σ_selected z^4 ≤113 N W^4`.
   Thus the selected normalized fourth moment is at most .226.
   The proof views the injective columns as a permutation of a
   nonnegative filtered subgrid, not an independent column multiset.

The first follows by the exact quartic rectangle identity and
an entirely integer comparison with the expansion of W⁴:
write n=R−1 and s=S−1. The cross/side terms are bounded by
`(30 n(n+2)+15)m³s`; the coefficient is no larger than
`4(n+2)(3n²+6n−4)`. The first binomial cross term in W⁴
already pays that charge. The scalar width coefficient satisfies
`250(n+2)(3n²+6n−4) ≤821 n³` for n≥43 by expansion at n=43.
No ordered-field algebra or numerical approximation is needed for
either result.

Pin: released Lean 4.33.1,
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, stdin only, one thread.
Actual successful checks:

| File | Wall | Exit | Audits |
|---|---:|---:|---|
| CubicFourthMomentBound | 8.630474420 s | 0 | 6 new (5 standard-only, 1 axiom-free) |
| CubicSelectedFourthMoment | 8.765842317 s | 0 | 2 new, both standard-only |

All other audited entries are copied dependencies. The first
bound run exited 1 in 8.243998807 s: the field-notation call
`hs.trans h` resolved to nonexistent `Int.NonNeg.trans`.
Replacing that line by an explicit nonnegativity proof with
`omega` is the only correction; the exact failed input and log
are retained. The successful logs have no sorryAx. Unused-simp
warnings are retained as actually printed.

```sh
timeout --signal=TERM --kill-after=1s 23s lean --threads=1 --stdin < CubicFourthMomentBound.lean
timeout --signal=TERM --kill-after=1s 23s lean --threads=1 --stdin < CubicSelectedFourthMoment.lean
```

This settles the integer-to-selected-grid fourth-moment step
only. Casting it into the real norm, the weighted exponential
majorant, and applying the final 750 terminal theorem still need
the Mathlib integration. No cloud compute, official checker,
or extra finite sweep was used.
