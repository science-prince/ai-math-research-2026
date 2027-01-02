# Unit-triangular and exponential centering of the same cubic minor

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Independent Lean integration for the exact cubic leaf, **not** a complete registered Lean proof or an official stock check.

The determinant throughout is the actual complete signed finite sum from the [rank integration](../20261230-cubic-complete-determinant-rank-lean/). Four new Lean fragments:

- **CubicTriangularDeterminant:** replacement by any finite combination of strictly earlier original rows preserves the determinant when the diagonal coefficient is one. The proof changes rows from the largest index down, so every earlier row used is still original. It proves sparse row linearity and reduces the off-diagonal terms to equal-row zero.
- **CubicBinomialTriangularSpan:** the dense Pascal/binomial polynomials span each degree cutoff. Subtract the leading term and drop the zero last coefficient. A shifted monomial \((X-C)^k/k!\) has the same leading coefficient as \(\binom{X}{k}\), and its difference is a linear combination of strictly lower binomials. The characteristic-zero condition is the stated injectivity of the natural cast.
- **CubicActualCentering:** in a fixed phase, all of those lower-\(k\) rows have the same multiplicative column weight and occur strictly earlier in the literal row indexing. The exact selected minor is therefore unchanged and nonzero; no separate determinant law or different choice of columns is assumed.
- **CubicExponentialCentering:** for any supplied field exponential with \(\exp(0)=1,\ \exp(x+y)=\exp(x)\exp(y)\), and the substitutions \(a_1=\exp(m\ell-\lambda)\), \(a_2=\exp(\ell)\), the original determinant is exactly its column-scale prefactor times the genuine centered bivariate determinant at \((1,1)\). The proof checks actual row and column scaling, converts powers to exponentials, and proves the full-grid identity \(\sum_i(l_i-(L-1)/2)=0\); the row factor is exactly one. The matrix formula is defined for arbitrary \((Z,Y)\), with entry proportional to \([Z(X_j-C)]^{k_i}\exp(Z\tau_i\ell(X_j-C)-Y\tau_i r_j\lambda)\), which agrees with the paper when \(C=W/2\), \(X_j=r_jm+w_j\).

This layer is algebra only: actual real/complex roots, logarithms, embeddings and exponential identities still need to be instantiated, and the convergent series must be connected to the finite coefficient formulas. It does not enlarge the kernel-verified finite sieve or claim the full leaf in Lean.

## Replay

From this directory, with the original Lean 4.33.1 available:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Actual unchanged Lean execution: EXIT 0, 21.138 seconds, 278 axiom audits, including 21 in these four fragments. Every audit reports either no axioms or only the standard subset of `propext, Classical.choice, Quot.sound`; no errors/warnings or placeholders. The frozen raw log is included. Nothing here uses `native_decide`.

Exact stdin SHA-256: `d31d1ba8719e2acb6b4558e155d906adad60ba633261e97f0df1084e1b94a320`.

| File | SHA-256 |
| --- | --- |
| `CubicTriangularDeterminant.lean` | `0746317a2b56c94503a7a7e6663ee11ca71a77254be156fd0decb3bf6061709f` |
| `CubicBinomialTriangularSpan.lean` | `2c85a3956bae36a54f8a5556e22e3ad8a977fc9f39c60b1bbbba2f5072e92a7c` |
| `CubicActualCentering.lean` | `b2aaae27f241060acd9bccaf9dae2bb6f12650d321002146c85a405fec703980` |
| `CubicExponentialCentering.lean` | `c068402f819cef45068e8045e4f8feb92ec54be2636bf9c4fde882ab9489b95b` |
| `CubicExponentialCentering.actual.log` | `c1a045e30aac6fc3a8e54a1eb033260a8696704842c7a155bc37be839433935c` |
