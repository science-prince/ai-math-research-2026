# Shared ranked atlas for two finite packets, and resource boundary

This is a personal finite-proof engineering checkpoint, not a submitted or accepted official H2 proof and not two full new phase closures.

* Same independently generated ranked dictionary (2,066 symbols, 9,299 hex bytes) across the first 64 candidates of the regular e=200 layout and first 64 candidates of separately formatted e=104. Their exact legacy key lists are used for this isolated packet experiment. All 59 bitmaps used by these packets were literal full cubic nonimage masks validated in Lean with `readyLiteral`; the other indexed slots are deliberately not populated as global canonical masks. Actual `SharedRankedAtlasTwoPackets` EXIT0, **56.223 s** for both packets and literal-table proofs, only the standard axioms on both declarations. This is 128 audited packet rows, not any full additional phase.
* Matched 64-row e=200 comparison in both orders passed with only standard axioms. Old explicit masks 3.020s and 3.745s; masks computed on demand from the canonical cubics 6.867s and 10.151s. Less source data can cost more checking time. The fresh two-packet rerun importing the shared previously proved definitions reached its own 25s cap (EXIT124; no new verdict). The current array is computed by an index map, so a dense literal array is the next hypothesis, not a claimed speedup. `SharedRankedAtlasDenseDraft.lean` is saved **unrun**, explicitly for a future exact two-packet benchmark.
* Global exact external layout: 120 phases / 284,609 coarse rows; median 1,705.5 rows; e=200 has 1,228; e=104 has 2,177; e=136 largest with 8,012. True literal complement payload across 544 moduli is 327,478 hex bytes. Ranked witness stream + dictionary + complete mask literals would total 1,460,787 raw bytes, excluding all proofs, phase masks, key derivation, prefix, and source wrappers. This cannot establish actual 1,850 KiB or 30min compliance. The observed e200 whole-phase 62.423s role is limited to a single phase, in previous immutable checkpoint `17431bb783f3eeda76518bbdd027eae80fd17a52`.
* Exact existing-input normalization and exceptional arithmetic: `9c11b1e5803ba8f79db6357050567485877a5945`, `84729b9202b0a18e3ab27822def0871a51a15d5b`.

## Next verification gate
1. Replace mapped atlas with a dense literal checked array, first verify both actual 64-row packets again. Compare with the failed warm replay; retain the literal data and kernel proof for each modulus, no untrusted code used by the official checker.
2. Fully populate all 544 shared masks only after the pilot works. Work from the exact full old reproduction and ranked input: test complete computed-key e104 and worst-case e136 before attempting global aggregation; retain real wall timings and exact scope.
3. Assemble one genuine stock-compatible H2 file, measure its full source/runtime under the original checker, and make no official H2 submission until it actually accepts. No arbitrary phase partition as a submission strategy.

## Hashes
* `RankedOldMaskPacket200.lean` `9ea79a33efd1c873285979894c0510f4d7358d61ce0f2bded7f93ea88013030e`
* `RankedCanonicalMaskPacket200.lean` `72288a7ab282b86de7a8de04ce673308d1093fb8e32e708731b64766a01d9560`
* `RankedOldMaskPacket200.actual.log` `a08b00ed72c39306bc43e3697ced6a5290c777a0306257e02a227aa68fc67a9e`
* `RankedOldMaskPacket200.timing.log` `056aa662f0eba328c049843d274b8d6d0ab78888cbe6687f94565791b6d280cb`
* `RankedCanonicalMaskPacket200.actual.log` `a08b00ed72c39306bc43e3697ced6a5290c777a0306257e02a227aa68fc67a9e`
* `RankedCanonicalMaskPacket200.timing.log` `1e3918d28558814ff749495bb9a7c8e5cd2655a5134b9e3ca104b384c22a4fbf`
* `RankedOldMaskPacket200.reverse.actual.log` `a08b00ed72c39306bc43e3697ced6a5290c777a0306257e02a227aa68fc67a9e`
* `RankedOldMaskPacket200.reverse.timing.log` `c3e8199028e999e789f5a1aa4a263912a3e1b984fc1a7696115ee77708a00391`
* `RankedCanonicalMaskPacket200.reverse.actual.log` `a08b00ed72c39306bc43e3697ced6a5290c777a0306257e02a227aa68fc67a9e`
* `RankedCanonicalMaskPacket200.reverse.timing.log` `2ff42c37d52285d4fabcb0f9304622b028a176f25b8c8da6148126fd75ddfef8`
* `ranked-global-atlas-layout.audit.json` `55648bcec058046de951967f2eae629830e3f314444b6028b302c21714b8e69c`
* `make_global_atlas_two_packets.py` `572ee778b91f0b770a34d9dd7b00bf32446bf726622b2ffc3644727a0b66f1c6`
* `SharedRankedAtlasTwoPackets.lean` `19c0308371b6e35566220e71db6c8bc827fa17ace42a4a6578a328ecbaafa484`
* `shared-ranked-atlas-two-packets.generation.json` `46dd35c95028af3357053b1c27484cc2bd7f01e055812505cc8dd1f07dd044ec`
* `SharedRankedAtlasTwoPackets.actual.log` `a9ba01d131ff0307b8e04c2ee5b09e014367e2731b7b065119269a2afb46b891`
* `SharedRankedAtlasTwoPackets.timing.log` `9be3aea18e42aa0b6070e3ff28cf188b3a37d2bd15539e33f2ebcf1605e5fb3f`
* `SharedRankedAtlasFreshReplay.lean` `6d9f2067126cff8df3a2ac3577a0f1b4188d80edb996996285d9f0f48dfb5e14`
* `SharedRankedAtlasFreshReplay.actual.log` `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
* `SharedRankedAtlasFreshReplay.timing.log` `6630b16a61ba29255a4e8cead7d1220e5ccbd29b2fd9ed4401255564f7a24e5d`
* `SharedRankedAtlasDenseDraft.lean` `1a724b9490920a3ec85f3541dc163190775b18a7d2a02751758d73a672d4c9b8`
