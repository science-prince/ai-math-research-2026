# Matched late-window Lean kernel scheduling controls for exact finite H2

Two consecutive held-out windows, with starts 7,602,176 and 7,864,320, each of width 262,144, all 120 legal phases in each. The compared sources use byte-for-byte matching packed phase data, 1,521 and 1,518 retained rows, the same indexed exceptional tail, and the same pinned local Lean 4.33.1/mathlib/certificate imports. Their typed combined close the same prime-grid inequality through 8,126,464 (exclusive) with only the three standard axioms. The local controls each used two diagnostic Lean threads and a 150 s safety cap. These are matched local kernel controls, not original stock results.

| Placement of the same two closed decisions | Actual exit | Wall seconds | Peak sampled RSS KiB | Minimum machine available KiB |
|---|---:|---:|---:|---:|
| Two separate theorem declarations | 0 | 77.380 | 6,423,340 | 3,139,540 |
| One theorem over a list of two windows | 0 | 71.766 | 7,287,880 | 2,306,020 |
| In proof arguments of two ordinary verified Slice definitions | 0 | 56.437 | 4,965,456 | 4,603,980 |

Packing all decisions in one reduction is not the memory fix in this test: peak rises by 13.46% against separate theorem declarations. The inline Slice Form reduced peak by 22.70% and wall by 27.07% against the separate declarations, and peak by 31.87% and wall by 21.36% against aggregate. The test was one matched sequence, not repeated orders; do not infer a full run time from it.

The pinned Lean source explains the placement difference: its ordinary definition path is synchronous at elaboration; only the lone theorem-body path is dispatched asynchronously in `Lean/Elab/MutualDef.lean`. In `Lean/Elab/Tactic/Decide.lean` the `+kernel` choice adds its checked auxiliary lemma synchronously. Inline closed proofs therefore give the kernel one decision at a time instead of keeping an aggregate decision or independent theorem-body tasks alive. All bits and validities are still checked by Lean, inside one full candidate under the same actual rules. No tactic options beyond official permitted numeric scoped settings are in the full draft.

The exact full 262,144-width V19 draft (1,781,807 bytes, SHA-256 1071285ed65aade48fd2a51b01667c81132ffa373fda2762753f89f29648e5cc) is included losslessly, and exact 65,536- and 196,608-width hashes and lint JSON are recorded. All original lint-only checks accepted their precise source; the exact 33-window single file is not yet kernel-checked by the original stock verifier. Its numeric production window data are exactly the same as V15. No official H2 PR or full MSE claim.
