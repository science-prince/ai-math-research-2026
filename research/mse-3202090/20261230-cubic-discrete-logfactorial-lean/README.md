# Finite log-factorial bound for the actual six-phase polynomial scale

Partial Lean 4.33.1 formalization for `mse-3202090.R1.H2.R3.H1`. Replaces the paper's factorial integral comparison by a directly summable finite potential. In its last step the sharp potential bound saves an additional half logarithm, so the normalized correction is exactly `(log K + 1/2) / K`, not a larger expression with denominator `K-1`.

* `CubicDiscreteLogBounds`: logarithm inversion, anchored bounds and discrete monotonicity from elementary scalar laws, and the direct one-step bound for `A(x)=x² log(x)/2-x²/4`.
* `CubicLogFactorial.factorial_prefix_normalized`: finite-sum lower bound for the actual factorial logarithms, using only the positive individual exponential Taylor term and the elementary scalar log laws. `factorial_correction_750` gives the strict `log K-1.501` lower bound for `K≥11100` from the explicit endpoint `log(11100)<9.4`.
* `CubicLogActualScale.six_phase_actual_polylog_upper`: exact six-fold grouping of the actual row degrees, exact factorial product logarithm, and strict `log(polyScale)<P*4.77` for the same `polyScale` used in the already checked six-phase determinant upper. The second endpoint premise is `log((W/2)/K)<3.269`.

Both endpoint premises and scalar laws are explicit; this module does not prove the concrete real/complex scalar instances, parameter geometry, root and logarithm sizes, final analytic contradiction, or the complete kernel sieve. No official stock submission is claimed.

```sh
set -o pipefail
python3 replay.py | lean --stdin
```

Actual exit 0 in 4.310 seconds on original Lean 4.33.1, 33 explicit axiom audits, no diagnostics or nonstandard axioms. The replay extracts the four exact existing structural definitions and otherwise uses the three new files.

* Combined stdin: `b64d412cb1f64a4445c3378ffadfe390bd566f55bd76da0512b7cc366af7b882`
* `CubicDiscreteLogBounds.lean`: `18756331efb01c591695c39117fa8c9f8f8d9f3eddf0350a31f0fc70772a2048`
* `CubicLogFactorial.lean`: `1a1f0c85aa0dcc9241a54a5541c61136c89c373439987b4cafa8c1077f2d361e`
* `CubicLogActualScale.lean`: `121dca718057c371d04a74c3662dc69985279773407b4de0829bc7a44bbab78c`
* Actual stdout: `28e9459b9722c0abe1eb2a20deb97dbbbdf7b1aa86359d592476d7ead0c4c947`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
