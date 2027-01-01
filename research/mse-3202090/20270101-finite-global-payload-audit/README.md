# Exact finite-child data normalization and two local packing pilots

This is a reproduction/engineering checkpoint under personal research PR #457, not an official submission, a new finite coverage extension, or a complete single-file proof of the finite child.

## Global external replay
* Exact input source archive: SHA-256 `f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d`, archived at commit `2547f7d9e58abe5dde39dcea728b3ad95de33dc0` in `research/mse-3202090/20270101-cubic-840-clean-reproduction`. The generator expects this gzip at `../prime-phase-final/full-local-840-reproduction.tar.gz`; it first verifies that exact digest.
* Regular seven layouts cover 119 phases; separate legacy phase 104 was recognized and normalized as the remaining phase. Replay passed for all 120 bins, 4,508 packets and 284,609 coarse rows. Independently recomputed 17,379 divisibility witnesses and 461,975 modular witnesses using direct cubic residue images; 1,023 old tail branch tags were parsed and counted, not independently reproved. Both 11-bit and varbyte representations roundtripped every tag in every packet exactly.
* Numerical payload only: old decisions 9,120,332 bytes, 11-bit hex 1,465,683 bytes, varbyte hex 1,382,693 bytes. Neither number includes prefix certificates, global Lean definitions, proof wrappers, phase masks or computed-key declarations. The regenerated JSON gzip is not stored again here; archive input + generator determine it by the logged digest. No claim that the full official Lean size or time caps are met.

## Genuine pinned local Lean experiments (not the whole finite child)
* `PackedPhase20011`: all 20/20 compressed 11-bit packets for e≡200 mod 360 passed, 1,228 rows, 5,664 bytes of literals vs the previous 6,306. The single e=200 run took 73.49s; it is not evidence of a speed improvement. Its shared divisor table costs space unless amortized.
* `PackedPhase200Cached`: same complete e=200 phase as the prior 16-bit replay, 15 checked literal periodic masks, kernel EXIT0 in 100.77s, standard axioms. Prior (not cache-literal) replay was 97.96s; no speedup established. All 8,557,458 slots here apply to e=200 only.
* Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, matching public source dependencies in the clean reproduction archive and packed e=200 checkpoint. No extra axioms.

## Integrity
* `PackedWitness11.lean` `fd68b8306ad40f16b6062e923546aa4e61d3a93fc63b003037e3491cac36d453`
* `PackedPhase20011.lean` `31140df6a169ce9799d36583e533074b5e3c90d8ce3504c538a38f7a29350c3a`
* `CachedPackedWholeGrid.lean` `67cbde1afcaf1c6d2a49eb3500282a40c444059836aa58fc14747ced31a095fe`
* `PackedPhase200Cached.lean` `f63ed24a7b82d5916f132833c74e4da4267a14e763a3e6fb05d9b0d707d72c1b`
* `normalize_finite_witnesses.v2.py` `625020cefba5916e245fcb20ec78ad16b2d36ca319f88a01fe16fa38dd79fd7d`
* `make_packed_11_200.py` `457cfc6975fe7232e70f3486d7ff8e65026808848ca100d183a87b1a5872cd7e`
* `PackedWitness11.actual.log` `ae33514fd19bde4cad216837cb3fbe93c7386c2f7ea8738a27e4382c00081119`
* `PackedWitness11.timing.log` `31599382a1002d045599947979c3892fdcf5af9086eee6434a455a448bdfe09e`
* `PackedPhase20011.actual.log` `478f27c92b80e8d221c172e07ba76af185c24e1f10986600e41e70aa486e016f`
* `PackedPhase20011.timing.log` `48322e7625ff629fdb1b6892324b86b76ea33eecf9ac9fc970c62b6489c14a8e`
* `CachedPackedWholeGrid.actual.log` `b847d5597d9ce9882b2b7bb84fccb0d0b6ccc74dc6c65e938b5d8c7dccdd3ccd`
* `CachedPackedWholeGrid.timing.log` `0b227bd62220af0b9addc42f250cc0d80e532757446963b66033bad555d0eab2`
* `PackedPhase200Cached.actual.log` `40ec99b9ab99a2feb2d1cd2cbccc8dee86912324c8ebafaac5e3044062dad933`
* `PackedPhase200Cached.timing.log` `4cdd0cb1672a7ff7a98ee561b380cb465bd724f8f90c1a647d5e816c35057eb9`
* `normalized-finite-witnesses.v2.actual.log` `ad4eba494fe807323a1014e10b63365dbc8f8995ce9473d46e672402a2459139`
* `normalized-finite-witnesses.v2.timing.log` `ca01fb3706974f9455f2b41a17be28c761ceaa23814db2cfc7e856abcb1c4180`
* `normalized-finite-witnesses.v2.summary.json` `ad4eba494fe807323a1014e10b63365dbc8f8995ce9473d46e672402a2459139`
* `packed-phase200-11.generation.json` `1e4471f3de54b1e9d55096902fd2f48cb324240c64eff6d3a8a65d0583979896`
