# Init-only certified cached cubic-image interface

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30.

The accepted file proves that testing a bit in an exact cached image
agrees with the full local cubic-image test. It then propagates that
equivalence to checked witness packets and to the grouped phase rows:
`cached_cover_sound` and `groupedFast_sound` rely on an actual
`cacheOK` certificate for the supplied table. The negative fixtures
reject an invalid cache index and a missing phase witness. These are
general soundness statements plus small genuine fixtures, not a
large-block performance result.

The unmodified Lean 4.33.1 kernel
(commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) accepted
`CubicInitCachedMasks.lean` using only `import Init`, EXIT0 in
2.313 s. The actual audit has 40 lines: 25 already established
dependencies and 15 new theorems, standard/empty axioms only.

```sh
lean --stdin < CubicInitCachedMasks.lean
```

A separate attempted cached block for (512le j<1024) did **not**
complete: process SIGKILL/EXIT137 after 16.440 s, before its wall cap.
The tool explicitly truncated the very long combined shell output;
the captured bytes are in the diagnostics folder, not a successful
Lean result. Concatenate the two diagnostic input text files (A then B,
with no inserted line) for the exact attempted UTF-8 source. It is
not asserted to have been accepted by the kernel.

No larger finite coverage, scalable speedup, analytic Mathlib proof,
or official stock result is claimed. The separately established
[512-slot coverage in two strict files](../20261230-cubic-init-next256-grid-lean/)
remains the current bound on actually checked slots.
