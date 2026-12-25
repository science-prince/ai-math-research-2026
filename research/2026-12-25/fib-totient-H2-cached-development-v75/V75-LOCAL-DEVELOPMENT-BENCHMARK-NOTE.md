# V75 measured reusable Lean development core

The exact same already verified V61 interval, n = 6197 through 6708 inclusive, was rechecked using a private, hash-pinned development core. The literal case-proof suffix is identical to the standalone V61 source. Only the common development-core visibility changes documented in its manifest are used. No narrower statement or new arithmetic data was substituted. This is a benchmark of one matched source pair, not a claim of repeatability or a platform/official stock result.

| Local Lean run | Elapsed wall time | Peak process-tree RSS |
|---|---:|---:|
| V61 exact standalone, prior run | 131.002 s | 3,763,160 KiB |
| V75 warm hash-verified import | 70.549 s | 3,571,072 KiB |
| V75 one-time core build | 59.801 s | 2,530,020 KiB |

Measured warm reduction: 60.453 seconds (46.15%, 1.857×), 192,088 KiB peak RSS (5.10%). The measured one-time plus one-window sum is 130.350 seconds. Larger amortized savings are expected if subsequent comparable windows behave similarly, not measured here. Different runs had different available memory; all used guarded exact inputs and one CPU.

Warm trust=0 check EXIT0 with no warning, error, resource guard, or extra/nonstandard axiom. `WiderH2WindowProd.covered` audit only: `propext`, `Classical.choice`, `Quot.sound`. Peak/system minimum/start: 3,571,072/4,916,868/6,544,404 KiB. Guard cap 4,456,448 KiB, deadline 180 s. The compiled core hash did not change. This exact comparison was already verified by V61: no additional case credit, total strict physical coverage remains 2,720 (n=4501…7220 inclusive). Complete registered H2 and official H2 stock verdict remain absent.
