# Checked refined-phase intersection for exact modular tails

Exact registered context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. This is one finite-checker engineering
stage, **not new finite coverage**.

For every coarse exponent `e = m % D`, the actual finer exponent
`r = m % (D*g)` has `r < D*g` and `r % D = e`. At a given q lane,
every fine phase has a bitmask produced by the already checked
periodic coset witnesses. A set bit in the intersection for **all**
fine phases implies a set bit for the actual finer exponent and thus
excludes the same cubic equation. No witness for the true exponent is
assumed and no branch is skipped. Each witness still has its local
positive period and cubic-image failures verified in the kernel.

This combines the unchanged [accepted first next64 source](../20261231-cubic-init-next64-after512-lean/CubicInitSparseNext64After512.lean)
with the existing `CubicPhaseCoset` namespace from the
[accepted pooling archive](../20261231-cubic-phase-pooling-lean/),
and appends `CubicPhaseRefined`. The generic new
`refined_bad_sound` works for arbitrary positive D and g,
and `sparse_refined_excludes` plugs it into the existing exact
prime-and-phase prefilter without a separately listed tail cover.

## Genuine sample and replay

The already verified next64 has one residual coarse phase,
q=12841 and e=106 mod 120 at lane 22. Its three lifts mod 360 are
106, 226 and 346. They have validated periodic witnesses at auxiliary
moduli 37, 1873 and 19 respectively, with local periods 360, 720 and
360. The phase-AND test checks each lift; the negative fixture removes
the middle row and verifies the lane is **not** covered. The exact
end-to-end `next64_refined` proves the same all-phase interval
q=12313 through 13825 as the previous accepted sparse packet.

Tested with the released Lean 4.33.1 pin
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, stdin only, one thread:

```sh
timeout --signal=TERM --kill-after=2s 30s lean --threads=1 --stdin < CubicPhaseRefinedNext64.lean
```

Actual **EXIT0**, **18.719410651 s**. There are 57 audits, 54
standard-only and 3 axiom-free. Nine are the new adapter and fixture
declarations; 48 were already accepted dependencies. Exact input is
38,517 bytes, SHA-256
`56a0413c764f5789fce70dea7f996a2666a4ecd82cf7c6eb19e5a91222ceac4a`.
The exact merged stdout/stderr is 4,534 bytes, SHA-256
`66ed12420c3f8786c70b3c2e81df6ae5b02fe54f4a6193cea459bbf48a2d73a2`.

Contiguous Lean coverage is unchanged: 576 lanes in three separately
accepted files through q=13825. No wider window, full finite range,
stock checker, or official PR was run. No cloud compute was used.
See [the bounded scale assessment](ScaleAssessment.md) for the next
benchmark gate.
