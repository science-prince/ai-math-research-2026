# Exact finite Cauchy coefficient bridge for the centered determinant

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. The exact cubic leaf already has a paper-and-computation closure. This is an independent **kernel-checked formalization stage**, not the full registered Lean leaf or a stock check.

The earlier [algebraic centering](../20261230-cubic-exponential-centering-lean/) expresses the same chosen minor in terms of a centered bivariate determinant. The earlier [finite Taylor](../20261230-cubic-bivariate-taylor-lean/) module proves low-weight coefficient cancellation using the composition-of-row-degrees expression. The present stage identifies that expression **coefficient by coefficient** with the signed sum of the merged elementary exponential products, so the cancellation applies to precisely the coefficients to be majorized in the paper, not to a separate formal polynomial.

- **CubicFactorialCauchy:** exact finite convolution of \(a^j/j!\) with \(b^j/j!\) gives \((a+b)^j/j!\), including arbitrary nonnegative degree shifts. The proof splits a first-degree weight into the two derivative contributions, checks both range boundaries, and cancels the nonzero successor natural cast. No analytic series claims enter.
- **CubicCompositionCauchy:** a recursion on the complete weak-composition enumeration reduces its coefficient products to those binary convolutions. The two independent actual degree lists factor; arbitrary constant row prefactors factor out. Empty matrices and degrees below the total shift are included.
- **CubicActualCauchyCoefficient:** formula for each coefficient cell, exchange of the two finite degree sums with the actual complete signed permutations, and the genuine closed coefficient formula. For a permutation \(\pi\) the variables contribute \([Z^{D-P}]\exp(ZA_\pi)\) and \([Y^C]\exp(YB_\pi)\) with \(A_\pi=\sum_i a_i z_{\pi(i)}\), \(B_\pi=\sum_i b_i r_{\pi(i)}\), and common exponent shift \(P=\sum_i k_i\). In particular the actual merged formula vanishes throughout \(160000D+82400NC+80000N<70591N^2\). The same module identifies the literal centered matrix with the exponential-cell representation, and proves the exact evaluation as the sum of those same merged exponential products for a supplied additive-to-multiplicative exponential.

The natural-cast injectivity and characteristic-not-two requirements are explicit. No convergence or real/complex norm estimate is assumed to have been proved here. Connecting the actual exponential Taylor expansion, the real coefficient majorant, and the full finite kernel sieve remains work for a complete registered Lean proof.

## Replay

Original Lean 4.33.1, from this directory:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Actual execution EXIT 0, 15.764 seconds, 301 total axiom audit lines; the three new fragments account for 23. Every audit is axiom-free or a subset of `propext, Classical.choice, Quot.sound`. No `native_decide`, warnings or errors. The frozen log is included. Exact stdin SHA-256: `b3be2cdd1549afdcb4750ccf404a048963c0939940d47a111f3a27ce3e4f01c6`.

| File | SHA-256 |
| --- | --- |
| `CubicFactorialCauchy.lean` | `58653a25b6ba77afed997814fff78f0e1ea5510caa0afd17060590e8c4164dbf` |
| `CubicCompositionCauchy.lean` | `3d034f2b7b7c4648bd1434ae6812ab551e71053eddb2ec7b5ee9adca25d9da85` |
| `CubicActualCauchyCoefficient.lean` | `a7be2b244038ca6714fc11e40640284bf235c0319cf023d95a915f714e872162` |
| `CubicActualCauchyCoefficient.actual.log` | `e8e49f91e5d9b79fff317b8d9f93393eb2c37ab793deeed25b0cd9000217bef3` |
