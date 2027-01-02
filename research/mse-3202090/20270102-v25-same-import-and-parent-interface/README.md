# Same-import streaming folded checks and actual inherited-parent constructor interface

All three comparisons imported the very same two standard modules with the identical real list of 32 atlas mark words (77,330 half-image cells), and each closed its own Lean kernel theorem (actual EXIT0, propext only). This sequence ran stream first, then legacy, then direct list; earlier preliminary sequence was not identical-import and remains separately archived.

| Method | Wall s | Profiled type checking s | CPU user s | Peak sampled RSS KiB |
|---|---:|---:|---:|---:|
| Legacy list | 41.998 | 35.4 | 32.256 | 4,546,204 |
| V21 direct list | 32.285 | 28.5 | 29.603 | 4,194,572 |
| V25 streaming | 34.395 | 20.6 | 24.275 | 3,121,848 |

The streaming fold improves type checking and peak versus both in this exact pair; actual wall versus the direct-list alternative is variable (this sequence has direct list slightly faster in full diagnostic wall). It does not establish the total wall time of a full original check. The earlier preliminary 22.589s same-data stream result is a separate observation, not substituted here.

A fourth genuine local Lean pass copied the exact V25 production constructors into the previously kernel-checked exact inherited-parent module. The bridge to legacy validation, descending scan equality and the actual last-ranked modulus 4,999 checked mark all have only standard allowed axioms; EXIT0, 30.104s. This verifies the production folded mark interface, not all new prefix declarations or the original full checker.

The complete unchanged-window V25 candidate bytes/SHA and original **lint-only** receipt are already in personal #457 commit `5355c40930236857021eb11f51e41cfe18e844ca`. The upcoming full-context selected two-window test is a further distinct diagnostic. No original stock acceptance or H2 official submission is claimed.
