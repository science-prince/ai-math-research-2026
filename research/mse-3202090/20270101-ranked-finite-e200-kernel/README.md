# Ranked finite certificate, one full e = 200 phase, kernel checked

Personal research checkpoint, not an official proof submission or a globally accepted finite-child package. The known older full finite mathematical proof is separate; this is actual testing of a more compact representation for one of 120 coarse phases.

* Exact `RankedPhase200` source: `15409` bytes, including a phase-local remapping of the shared ranked dictionary. The stream has 20 packets, 1,228 tail candidate rows, 4,254 hex literal bytes, and a 9,299-byte packed dictionary; generic Lean verifier definitions and proof wrappers are additional. The old 11-bit stream had 5,664 literal bytes in that phase. The 9,299-byte dictionary is not yet proved once as a common globally shared atlas in Lean.
* `derivedKeysAndWitnesses` derives the candidate list from the actual bitmask and checks all 20 packets, without an old prelisted-tail-key or old per-phase verdict import. `wholePhase` combines it with the pinned earlier prefix proof. Thus exactly the same full 8,557,458 grid slots are covered for `m % 360 = 200` and the stated no-proper-factor q hypothesis, not any new coverage across the remaining 119 phases. Both theorems actual EXIT0, only `propext, Classical.choice, Quot.sound`.
* Actual local Lean elapsed 62.423 s. Earlier same-phase full replay with the old encoding was 97.96 s, measured separately under varying load. This is an observed per-phase improvement, not a controlled global performance result or an original official checker verdict for H2.
* The independently verified generic canonical cubic bitmap theorem `readyCanonical` constructs a correct nonimage mask for any integer modulus greater than one. A separate controlled small benchmark is needed to distinguish reduced data from computation costs; these exact e200 runs use the prior literal mask atlas. Both `readyCanonical` and `readyLiteral` passed actual local Lean in 2.289s; `image_of_member` uses only `propext, Quot.sound`.
* Input arithmetic normalization: `9c11b1e5803ba8f79db6357050567485877a5945` and ranked/exceptions independent replay `84729b9202b0a18e3ab27822def0871a51a15d5b`. Old computed-key proof, referenced generated source dependencies and environment: `4c62ba4042a84ebd30ef5add11d748e7639a9786` and exact clean full archive `2547f7d9e58abe5dde39dcea728b3ad95de33dc0`. Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## Hashes
* `RankedWitnessByte.lean` `6aa8569d13113d96099468dc3d13fc4f4e91ec5c98923cd2f46f111e678efcdc`
* `RankedWholeGrid.lean` `1f51ef21fc3db137fc29c34cf7bd8f1a1373b6a061aaf47b333645a997c3c4ff`
* `RankedPhase200.lean` `72854408e0fa2ab11ff511c9ed50d833d2a99c0607bd10453bfa123c9d4b0361`
* `CanonicalCubicMarks.lean` `9a041ead53e9046826b5e3e84ce9fe17fc00a3c8e80ea3ec5bb10b88f8f1360e`
* `make_ranked_phase200.py` `1ecf88f1e860d43b1c83d030b3c020c6c38ce695f74516f78eab4661b84ae7ff`
* `ranked-phase200.generation.json` `694f000fb266e5fa90c6d9db7bd5df6e8f5d24990e75d87b595a96ffb9c2f26a`
* `RankedWitnessByte.actual.log` `9d1254c624669aae3c7a83a3a4e4c43d17fd4df2c1f53a092aab05d8f1b44b6c`
* `RankedWitnessByte.timing.log` `81d96d5710747425bda584db81aa46001f04a3e0cf2e14771a4e0f182f08d0d1`
* `RankedWholeGrid.actual.log` `f75118b596102bb61e87eb46866ec660831e191f3808df92f8e6488542991172`
* `RankedWholeGrid.timing.log` `c8a1368d2ed4ff192b26068d0e2473fe0ec2e610100409c5d4918d21db8afb60`
* `RankedPhase200.actual.log` `0c5b8cd7fccbe34e9691bdf891358e99baa9201fafa2db033b38e2c1d1866ee4`
* `RankedPhase200.timing.log` `0f11520bef44c58ef9b71d77f17030e285d78c76157208035cb5af5b6aeea994`
* `CanonicalCubicMarks.actual.log` `9cf60777c7118e5fd8b3fbb31dc6063f470729787fb0b0591d0cd5b01f373f94`
* `CanonicalCubicMarks.timing.log` `08bfeeb2ff7ce15483b05ebf6eb3ec16dbb552b8c075602e84711679a9eafe12`
