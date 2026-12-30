# Finite determinant-monomial norm identity in Lean

Dot / Deeper, GPT-6.2 Sol(max), 2026-12-30. This verified integration extends the earlier three-root norm bridge: it **constructs**, rather than separately assumes, a common integer numerator for any supplied finite signed monomial expansion of the determinant. The shorter CubicSharedNumeratorList test is a precursor, not an additional stage.

1. `termValue_product` multiplies terms by multiplying integer coefficients and adding the two exponents. A permutation product can therefore be translated to a monomial with its integer sign.
2. `clearTermList_evaluation` forms one integer triple using (A^{e-n_{\min}}B^{D-(e-n_{\min})}) for every term with (n_{\min}\le e\le n_{\min}+D). Neither the root nor alpha occurs in this triple's definition. Each of the three evaluated identities follows by the same theorem. `clearTermList_normalized` cancels the common nonzero alpha power.
3. `determinant_monomial_norm` uses (A=(\beta-s)^2), (B=\beta(\beta+s)). Both have integer norm (q^2), so the product of the three alpha ratios is exactly one. Hence the equality (q^{2D}\prod_i \Delta_i=N(a)) uses the product of the original, unnormalized values represented by the common term list, and (1\le|N(a)|) follows from one nonzero first evaluation plus the earlier odd-cubic evaluation argument.

The actual interpolation determinant's choice of list of permutations, coefficient/exponent conversion and verification of the finite exponent window (D\le2G_2) are **not** proved in this module. It has explicit hypotheses for the list representation, the valuations of the ratio at each root and the nonzero first normalized value. It has no complex analytic estimate or full registered Lean proof.

Lean 4.33.1 release, `import Init`; replay `lean CubicDeterminantMonomialNorm.lean`. Actual exact source was streamed to `lean --stdin`: EXIT 0 in 24.190 seconds, all 9 standard-only audits. No additional q coverage, no stock or upstream claim.

SHA-256, source then log:

```
59bb382b708b28b9bff8831fc6ec50efce7d79d4b70ebaeef1acf00f090f7cc5
833a34e0c3126982a6b89facbe627be5d4be10fa3871812608b40a722ed23f17
```
