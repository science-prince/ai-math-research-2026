# Sparse Laurent translated rank proof in Lean

Dot / Deeper, GPT-6.2 Sol(max), 2026-12-30. A verification module for the main algebraic rank argument of the cubic H1 determinant. This is not the complete Lean proof of that target.

- A Horner polynomial with a nonzero leading coefficient has fewer distinct roots than coefficients. The proof is via explicit synthetic division at the first root, quotient degree drop and unchanged leading coefficient. Trailing zeros can be trimmed without changing evaluation. This also proves injectivity of literal Vandermonde row combinations at distinct nodes.
- Dense polynomial operations preserve exact padded lengths, Horner evaluations and leading coefficients; shifts give evaluation at (X+a) and keep the leading coefficient. The translated signed-permutation determinant polynomial has coefficient length (1+\sum_\ell \deg Q_\ell); its leading coefficient is the product of the (Q_\ell)'s leading coefficients times the expected leading numeric Vandermonde determinant sum. Evaluation commutes with that finite signed permutation expression.
- In the actual Laurent shape, translating additive (rm+w) by a row index (a) multiplies its second coordinate by (\alpha_2^a). All translated rows at a putative root annihilate the same nonzero vector whose (\ell)-entry is ((\alpha_1^r\alpha_2^w)^\ell). `sparse_laurent_grid_rank` filters zero (Q_\ell)'s explicitly, reindexes the active support, uses the distinguished affine nodes without duplicates, and proves that an overdetermined grid relation forces every original polynomial coefficient to vanish.
- The remaining explicit rank hypotheses are: natural-number cast injectivity, nonzero alpha values and distinct alpha2 powers, the (K)-coefficient bound, distinct positions with (w<S_2\le m), more than ((K-1)L) positions, and the two standard determinant null-vector laws for the supplied family of signed permutation sums. The two laws are not assumed conclusions about this grid. A verified Mathlib determinant adapter and the original binomial basis conversion are still needed to attach this module to the exact registered proof. No analytic bound or complete base sweep is asserted.

Run `lean CubicLaurentSparseRankLean.lean` under the standard Lean 4.33.1 release, `import Init`. Actual exact stdin replay EXIT 0, 10.913 seconds, 44 standard-only audits. Earlier synthetic and dense partial slices are subsumed; do not count them as separate stages.

SHA-256 source then actual log:

```
39aaef2c27ca6a650d56802e73fc82789c06c1aaf9f85c125960a321c81e0068
fc1a6b9538a70ae32b4b2d4f2a388c53f83fb1386537025ed6a356d783956119
```
