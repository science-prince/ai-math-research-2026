# The actual ideal-free cubic unit yields the (m>13300) threshold

Partial Lean 4.33.1 for `mse-3202090.R1.H2.R3.H1`. The final theorem concerns the same explicit cubic order element produced by the archived ideal-free unit packet, or its explicit inverse. No abstract regulator or fundamental unit is needed.

* `actual_real_unit_positive` uses the exact cubic unit equation and even exponent. `real_unit_nontrivial` combines the signed real logarithm bounds and the small error to prove this real value is not 1.
* `cubic_norm_with_pair` turns the three literal cubic evaluations into the real norm formula. `actual_unit_or_inverse_gamma` chooses the real value greater than 1. Divisibility of the norm after subtracting the sign, conjugate modulus square, and triangle inequalities give (q<8\gamma) for this same choice.
* `m_threshold_from_real_cubic_unit` derives the strict (m>13300) range from the actual order element, the required logarithm bounds, and the explicit exponential endpoint. The BigInt script independently checks (e^{889/50}<750^3/8) and the exact strict final margin (151/4).

The input explicitly assumes real/complex field structures, their scalar log/exp laws, a conjugate-pair norm identity, log inversion for the actual real unit, and the small logarithm bounds. This does not instantiate concrete complex roots, perform the full combined analytic Lean proof, or kernel-check the full finite sieve.

```sh
set -o pipefail
python3 replay.py | lean --stdin
node CubicGammaCeilingBridgeIndependent.js
```

Actual Lean 4.33.1 exit 0, 22.111 seconds, 47 explicit standard-only axiom audits, no errors or warnings. The 16 new audits are grouped as one result; 31 are dependencies.

Combined stdin SHA-256 `af7aeadf06e99f5e17c33e2fe35dc371deb36cb5f664bfb0aa4ab8b3a35d08f3`.

* `CubicGamma750.lean`: `8076fb8c9508cf0f565b071e104281782b444287126d9bdf51f289fbba9d36b2`
* `CubicUnitGammaBridge.lean`: `6a3e344215648a28ba6d630487afa4a8c7ba651ad1d696cd86a2bf08ddaf5f75`
* `CubicRealUnit750.lean`: `b32c64ac29dd9ac526244970a3d8cca8bb66fdecc55fe54fcee77f189a8a8a33`
* `CubicGammaCeilingBridge.lean`: `fab6f8f6a45cc4b06dc4d2914b6c15b85fbbb6a55866873efe757ad139b07ac0`
* `CubicGammaCeilingBridge.actual.log`: `3cf2d386201309df6c5a60de3accf5d83d6785fda18000dc4e9d7f6a625578ba`
* `CubicGammaCeilingBridgeIndependent.js`: `029f45b2a697532ec9ba29cc34dff17d916575990df999b4a14dfba08f34dac9`
* `CubicGammaCeilingBridgeIndependent.actual.log`: `ac2291dceaa44e2490486bf44628d9308abe8ff01390e50e6829f3257bfef207`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
