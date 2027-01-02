# Cubic roots, integral unit, and exact norm of the actual common minor

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Exact kernel integration, not a complete registered proof or an official stock check.

- **CubicActualRootValues:** instantiates the previously checked ideal-free integer order construction at an arbitrary field root. The same integral unit has the correct quotient, norm one and the divisibility of shifted unit and inverse norms. The exact \(\alpha_2\) denominator, norm-one products, relation \(\alpha_1 B=\alpha_2^m\), and the real rank ratio are proved.
- **CubicSameActualMinor:** the norm denominator result uses the literal Pascal/Laurent matrix, exact complete signed permutation list, and the same selected columns at \(x,y,z\), not an assumed determinant adapter. A nonzero first value implies nonzero conjugates and \(1\le q^{2D}|\Delta_x||\Delta_y||\Delta_z|\), with the actual \(D\) capacity bound.
- **CubicScalarEmbedding:** an explicitly supplied field embedding preserves the canonical minor and its nonzero value, so the minor selected over an ordered field can be used in the complex field once the standard embedding is instantiated.
- **CubicSpecificRootsPure:** verifies the literal algebraic split roots from a real-root and square-root identity, all three Vieta constraints, and \(u>1\) for a positive real \(u\) satisfying \(u^3-u=q>0\).
- **CubicConcreteLogAlgebra:** normalizes the paper's specific logarithm arguments and proves the exponential ratios from the three scalar log inversion equations; the small-modulus inequalities are not assumed verified in this file.
- **CubicCenterNormCancellation:** the product of the three centering factors is unit in magnitude. Squaring first makes all exponents integers; this does not assume a common branch for a sum of complex logarithms.

The replay intentionally selects only the earlier declarations needed for this algebraic stage. It uses the actual already-audited norm source, unit proof snippets, complete permutation enumeration and literal matrix definitions. Concrete real/complex analyticity, existence of the actual roots in those fields, the remaining normalized parameter estimates and the full finite kernel sieve are still separate.

## Replay

Original Lean 4.33.1 from this directory:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Actual original Lean ran EXIT 0 in 29.134 seconds with 171 axiom audit declarations; 44 are new. No warnings, errors, placeholders or `native_decide`. All audits are axiom-free or use only a subset of `propext, Classical.choice, Quot.sound`. The exact stdin SHA-256 is `dca5f0547fdc1c7cbbad3ac5c8017e7ec891edd0430547c8a3fba9be709a8c57`.

| File | SHA-256 |
| --- | --- |
| `CubicActualRootValues.lean` | `d3b18590ad4d658f9447f3e31899d59565410353740eaa647849d976dbe248bf` |
| `CubicSameActualMinor.lean` | `4c8bba6b145adcd76d4b39d95f64e07bce46b5567d1fd0141584486c671550f6` |
| `CubicScalarEmbedding.lean` | `f163de8a8f4f5bdc1bcca880a3f7fea8046b0bab3146b09925ccc9e4f6ee08b8` |
| `CubicSpecificRootsPure.lean` | `b2a7ff6893648ed8bb8ca6e6631f17c1bb37c7f3c36fa21362b30eb8b53d2dbc` |
| `CubicCenterNormCancellation.lean` | `99939ca4cd50081815932e72763a9392e01db28d102f3e0d5fe9e60d44398a5f` |
| `CubicConcreteLogAlgebra.lean` | `3d179f0b9494c208ba3d91ff4620a003305480fa08767177d75be1fae6e2d89c` |
| `CubicSameActualMinor.actual.log` | `2590c27b330016ea596f91a2b8f3c3f55f856364b45cd7f014a2cf7f8cad498b` |
