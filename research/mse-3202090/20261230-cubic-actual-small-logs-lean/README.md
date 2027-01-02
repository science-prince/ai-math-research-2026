# Small complex-log magnitude and the unbounded weighted radius

Partial Lean 4.33.1 for `mse-3202090.R1.H2.R3.H1`. The theorem uses the exact previously defined `smallEll` and `smallLambda` expressions and the integer radius powers of the actual six-phase determinant.

* `actual_small_log_sizes` works from the stated cubic identities for the real scale and root (u), the single embedding norm-square dichotomy, the magnitude of the real correction, and the ordinary disk-log norm inequality. It verifies `mag ell < 3.005/t` and `mag lambda < 5*t/(t^m)` without class-group or regulator input.
* `scaled_error_uniform` proves the scaled lambda term is strictly below one over the whole unbounded parameter domain. The proof uses the finite logarithm comparison, the exact ceiling sandwich and a strict linear slack, not a numerical grid or a claimed highest m.
* `actual_small_logs_scaled` supplies the two analytic input inequalities using exact powers `160000` and `82400*(K*6)`. It leaves concrete scalar laws, real/complex roots, norm-square and correction bridge, and the scaled real exponential endpoints as explicit inputs.

No combined determinant-and-number-field stock replay or full finite range is claimed. The independent BigInt script verifies the rational inequalities and directed exponential Taylor endpoints (including the four new scaled-log endpoint comparisons). Bridging these to actual Mathlib’s real exponential and complex log remains separate.

```sh
set -o pipefail
python3 replay.py | lean --stdin
node CubicActualAnalyticSizes750Independent.js
```

Actual standard 4.33.1, exit 0, 20.707 seconds, 68 audits = 55 already archived + 13 new, no diagnostics or nonstandard axioms. Combined input SHA-256 `e79f8dfda5c61ac2046c026bf23be2847aca73f1a15cb6dc834ea7c20dab85f1`.

* `CubicSmallLog750.lean`: `eb3838963fe3fd0232ff4973305ea05089593b34196cf89399241eb03bfb10c4`
* `CubicConcreteSizes750.lean`: `5c2afcbed308b71dbb574b1b69c30e6851f52a00473afee3f98648085b39c555`
* `CubicScaledError750.lean`: `c53ee0d657ac811375b1f4e400eb2fae715def47b1b158668a35ea02fffb6276`
* `CubicActualAnalyticSizes750.lean`: `462b6c5e672900c4607cfd9c9aab4f0a0e63390517b921aa0abbe84dfe5ab30d`
* `CubicActualAnalyticSizes750.actual.log`: `98f1ffb582140528a31026fa75293d3f1b3949a5a3582b2d4ceecb3abff8683c`
* `CubicActualAnalyticSizes750Independent.js`: `1455ea4a76a89dde79d8a2044b6665ca1b32032f78407c1b2132aa6a7b0e2b4b`
* `CubicActualAnalyticSizes750Independent.actual.log`: `a5ae2f86ca7c77edc9c37391f910c0bf235d0d58c511ce58da55bbabd96af74f`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
