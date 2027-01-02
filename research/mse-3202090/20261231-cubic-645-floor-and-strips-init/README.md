# 645 quantile capacity: initial pure Init algebra is kernel checked

This is the first local Init module supporting the new
[645 paper proof](../20261231-cubic-645-quantile/Quantile645.md).
The accepted fixed source is SHA-256 `2fc558366527ab6bc2b415dd503cae6f0af39e0ddf67bb01f11b456ef974fd26`.
It ran on Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
one thread, stdin only, and **EXIT0 in 1.580982921s**.
The four audit lines contain only standard axioms and no sorryAx.

It proves the unbounded floor-prefix sum, its exact quotient/remainder
identity and inequality, and the two-sided six-strip algebra given
three cap inequalities. It does not yet prove those cap inequalities
for an actual injectively selected rectangle or the phase-position
connection. It does not constitute either the 645 analytic chain or
any finite q-grid extension.

The first exact failed diagnostic and source are present under V1.
The only fix was the argument order in `Nat.mod_add_mod`. No Mathlib,
cloud run, finite sieve or official submission occurred.
