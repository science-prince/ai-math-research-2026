# Kernel-checked phase-coset owner pooling

Research stage for `mse-3202090.R1.H2.R3.H1`. This checks the combination of the previously accepted Init-only `CubicPhaseCoset` core, the archived one-line owner-pool projection fix, and the frozen phase-coset pooling adapter. Only the repeated module headers were removed in the assembled file.

`exact_pooled_word` proves that dictionary reuse and regrouping by exact owner phases do not change any bit. `pooled_mask_exact` applies it to the literal seed/period/fuel keys and arbitrary windows for every phase in the supplied list. `pooled_mask_sound` transfers the original checked coset witness soundness to that same pooled mask. No loss or truncation of exponent residue classes is introduced by pooling. It does not assert that the actual large window masks are all covered.

Actual local command on released Lean 4.33.1 pin `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

```sh
timeout --kill-after=2s 23s lean --threads=2 --stdin < CubicPhaseCosetPoolCombined.lean
```

Exit **0**, 2.539465095 seconds, 45 standard/empty audits (35 prior dependency entries, 7 owner-pool entries, 3 direct integration entries, 2 axiom-free overall). Exact source is 25,183 bytes, SHA-256 `dcd935a83a1a51c2ac8e2875e9717d55f19eeb20e22022df5624b93168bb0f70`; the 3,571-byte raw log SHA-256 is `d7858f30441dd68bdd57047effe076b150ed64dab2c1a977c921027998aa5840`.

No additional complete grid slots or bulk-sweep timing: actual finite Lean coverage is still the prior **512** grid slots through 12289 in two blocks. The older sampled mask benchmarks and large independent paper sweeps are separate evidence. No official stock run was started.
