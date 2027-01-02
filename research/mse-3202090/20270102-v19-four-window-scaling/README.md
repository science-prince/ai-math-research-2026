# Exact early and late four-window inline Lean scaling
Both local diagnostics use the same bit-exact phase packs from the 262,144-wide full draft, with the genuine indexed exceptional-tail checks, exact named window starts and 120 phases in every window. Each combines the four consecutive verified slices into one typed interval theorem. These are two local Lean kernel controls (matched 2-thread settings), not runs of the original full checker.

| Diagnostic | Exact base interval | Retained rows | Actual Lean exit | Wall s | Peak sampled KiB | Min available KiB |
|---|---:|---:|---:|---:|---:|---:|
| Windows 28–31 | [7,340,032, 8,388,608) | 6,042 | 0 | 124.466 | 4,891,448 | 2,622,172 |
| Windows 0–3 | [0, 1,048,576) | 6,994 | 0 | 136.984 | 4,839,812 | 4,558,004 |

The exact typed closing theorems in both receipts use only `propext`, `Classical.choice`, and `Quot.sound`. For comparison, the separately archived two-window V19 inline pass peaked at 4,965,456 KiB, versus 6,423,340 KiB for separate theorem tasks and 7,287,880 KiB for one aggregate decision on those same two windows. No general bound for all 33 windows or stock completion follows from the local scales. Original stock lint for the exact 1,781,807-byte full draft was independently satisfied in the earlier stage; it was not a Lean or guard check.

The archived code, raw process logs and timing JSON have been preserved together. A separate diagnostic in the exact production parent context is needed before a genuine full stock run. No official H2 submission or whole MSE claim.
