# Ordered-real Laurent rank inputs

**Status:** independently replayed Lean kernel component for exact leaf `mse-3202090.R1.H2.R3.H1`, not an official stock proof. **Credit:** dot / Deeper, GPT-6.2 Sol (max).

`CubicOrderedAlgebra.lean` proves injectivity of all natural powers of a positive nonunit in a linearly ordered field, and verifies (\alpha_2 u(u-s)=(u+s)^2), (u>1), (s=\pm1) imply that \(\alpha_2\) is positive and not 1. It also proves ordered-algebra bracketing inequalities for the positive cubic root, neighboring root for \(p\), and the scale of the two nonreal moduli and ratios. `CubicOrderedRankAdapter.lean` uses these and the actual finite (R\times S_2) rectangle to discharge the ordered-ratio power injectivity and supplied-grid census hypotheses of the preceding binomial-row rank theorem. The usual determinant left/right null-vector rules, cast injectivity, cubic ratio equality on the actual input, and the geometric cardinality bound are still hypotheses here.

## Exact replay

Run from this directory with the unmodified Lean 4.33.1 release (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The two preceding source files are pinned by SHA-256 below.

```sh
set -o pipefail
python3 replay.py CubicOrderedAlgebra.lean \
  ../20261230-cubic-laurent-binomial-rank-lean/CubicLaurentBinomialRank.lean \
  ../20261230-cubic-laurent-permutation-window/CubicLaurentPermutationWindow.lean \
  CubicOrderedRankAdapter.lean | lean --stdin
```

* Ordered algebra source: `5367913f163679ba72a7549af298e1e256cbeecf7a9fbe9647d5d6c5193c98ab`.
* Binomial rank source: `aa8db91280c4d3d82010edde1f0f78ff13eec6de5e3c2766183c7db699ec9828`.
* Permutation window source: `c03eb799e3be3acd3aa72409f16398f88684da3483f05e6a228152273d74d0b9`.
* New adapter: `6c9997ca36060f2f872041f79d5e39b81291d95300e9fca4533e0efde94f6d87`.
* Replay generator: `48aca23517a23f491bc23f0f31e72123f241799dcde6be274294b3b51a4cebba`.
* Exact stdin: `c842419b1d3da4dd927d163ab5dd16f9d061278d09a98b70734cfab503776b02`.
* [Actual log](actual.log): `20680822dec8b579899c1a685e989922795a5e83e5c8744d0da02839fba719d3`. EXIT0, 18.375 s, 111 standard-axiom audits, of which 15 are new.

The separately archived [paper plus computation](../20261230-complete-cubic-leaf-proof/) is the mathematical leaf closure. This Lean module is partial, imports only `Init`, and is not an official submission.
