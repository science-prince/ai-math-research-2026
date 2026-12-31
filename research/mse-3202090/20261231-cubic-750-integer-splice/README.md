# Staged 750 analytic integration, not yet checked in Mathlib

Exact Even cubic target context: `mse-3202090.R1.H2.R3.H1`.
The eventual proposed theorem is q<421,875,000, with the same prime,
order, and even m≥14 hypotheses as the formal 840 theorem. It is
an easier proof of the old paper 750³ cutoff, not an improvement
over the existing stronger paper 675³ cutoff.

## What actually ran

`Cubic750IntegerMoments.lean` combines the already checked integer
second-moment inputs, the new fourth-moment and injective column
bounds, and three centered-row moment theorems in one file
without duplicated namespaces. It supplies the exact zero
centered first moment and the division-free row variance bound:

    5000 Σ(2j+1−K)² ≤ 1668 K (K−1)²      (K>11100).

The authentic Init Lean check at 4.33.1
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` exited **0**
in **10.569937599 s**, one thread, stdin only. The log has 29
standard-only and 6 axiom-free audits; 3 are the new row-moment
entries. The 31,216 B input SHA-256 is
`ea4dff372980f6ba71cbcc78c2402a13049a01b0e940459ac41a93eb3b3b8170`,
and the 4,430 B raw output SHA-256 is
`80ffb24ef9a7d5852ee219d9c738f99a57ea0f59b682dc62ca96b4e187301ad0`.

## What remains unrun

Every `.DRAFT.lean.txt` here is a source candidate, not a result.
Use matching module names when compiling the copies in a suitably
authorized environment, without using any provisional theorem as
an already accepted input:

1. **Cubic750YoungProduct**: pointwise rational square, list-weighted
   cap, exp(0.6) endpoint from the known ConcreteLogEndpoint, and the
   product discount. This tests the small real helper in isolation.
2. **CubicPlain750Endpoint**: adapted copies of the existing 840 root
   parameter, geometric cost estimate and terminal argument; target
   cost 6.5 and normalized polynomial bound 4.47003.
3. **Cubic750RealMoments**: cast the exact integer rectangle/row
   certificates into real moment inequalities. It imports the
   combined integer module (do not also import a separate copy of
   CubicMoment675Normalized, which has declarations already there).
4. **CubicPlain750ConditionalAnalytic**: an explicit conditional
   wrapper adapting the accepted 840 same-minor analytic path. Its
   `polyAdapter` hypothesis is deliberate; this is not a full theorem
   with that hypothesis removed.
5. **CubicPlain750Polynomial**: applies the real moment/Young
   inequalities to the actual signed permutation and selected
   columns and attempts to supply the wrapper's `polyAdapter`.
   Only after the entire chain checks does this give the 750 analytic
   theorem. No source here provides the large finite Lean certificate.

The exact rational terminal comparison used in this conservative
wiring is `10.97213 < 10.980589025` (positive margin .008459025).
The earlier analytical proof that bounds log b directly gives
the slightly sharper left side 10.9721. The conservative wiring
does not silently equate P and Z.

| Candidate | Bytes | SHA-256 |
|---|---:|---|
| Cubic750YoungProduct | 5,759 | `3a6c268b81dd465f663072846d7d54b1e2f10526fbfd0475824b0f40f4ca5e22` |
| CubicPlain750Endpoint | 7,727 | `e9daa5002578fe0b151beee8d684419b3e1cc0788de2b7cbb96d1390e9bd3b46` |
| Cubic750RealMoments | 6,121 | `becb562bb5ce3a428bf7a8fed3d336f3a19595573123b4ec0060ee9d684b0501` |
| CubicPlain750ConditionalAnalytic | 11,559 | `78b50e8c1279e12d690c02ed9795c6992e6c04b186216f6f90e3fa6b4ce3e73b` |
| CubicPlain750Polynomial | 7,286 | `d3b15e52a0b4f4b2760bcf90133c08c35c644bf59032657d538827d2265cc19f` |

The prior 840 replay supplies the source manifest and pins:
FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
Plausible `b7eb3304aeae834b12dda98993a37f6a41f6f0bb`.
The present readable local checkout had source but not the compiled
Mathlib/840 libraries, so none of these candidates ran. Do not
count the type-checked Init module as Mathlib validation.

The previous 840 cold run recorded ~254 s to hydrate its Mathlib
cache and ~274 s for the full frozen module dependency sequence.
Warm prebuilt modules would permit a scoped check of the new
adapters; a cold full rerun needs the cache plus the unchanged
dependencies before any new code is checked. A first authorized
validation should be bounded and stop on a failed prerequisite,
not run a finite q sweep, and not submit anything officially.
