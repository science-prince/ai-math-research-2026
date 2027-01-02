# V28 actual exact held-out timing pair

Both actual local scopes are the same production V25 windows p1 and p30 (width 262,144, 120 exponent phases each, 1,762 + 1,518 retained phase-position rows). Both modules import identical exact parent/memo data; their full numeric t1 and t30 source blocks are byte-identical. The shared parent module only prechecked p0/p29, not these held-out windows. The global memo-route equality for all 960 routes was separately checked from its actual source (EXIT0, 48.786 s, `propext` only). The earlier generic batch equivalence is the independent stages at `7dd2986bf43f941a9b6076fc172b46fc27d0e878`.

- Baseline: EXIT0, 111.472 s wall, 88.399 s user CPU, sampled RSS peak 6,801,596 KiB, min machine available 3,896,156 KiB.
- Memo: EXIT0, 189.115 s wall, 108.868 s user CPU, sampled RSS peak 6,478,668 KiB, min machine available 4,270,300 KiB.

Memo wall savings -69.65%, user CPU savings -23.16% in these exact paired runs (positive is a reduction). In either direction this is a scoped result, not a whole-source runtime prediction. Tests use two Lean threads, are serial in the same environment, and each has the same 225 s local diagnostic cap. They do not replace the original stock run or attest to any exact H2 submission or whole-MSE result.
