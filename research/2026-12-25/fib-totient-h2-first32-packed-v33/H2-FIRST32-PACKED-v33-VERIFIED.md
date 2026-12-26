# First contiguous 32 Lean-certified H2 comparisons

Exact local strict Lean EXIT0 for source SHA 81ccfeead1a6f3e730dff187d1c3350965ca8a54ee8d09cb7bdce73e76b3ad97, 127 standard-only or axiom-free audits. Elapsed 31.903s, measured aggregate peak 3468096KiB, minimum available 6232416KiB. Raw 10421B, SHA 80a4016ed5b9e9282a475f57ae383656873a6e848e8295a164a8a3c0caa9957d.

`WiderH2RoutePilot.all_first32` proves **every** adjacent comparison for n4501 through n4532 (inclusive), not just representative scalar tests. Packed independent byte data include 29 ordinary baseline choices, 2 unfiltered dyadic choices and 1 wheel30 choice. The checking theorem only evaluates the indicated route, not every possible route, and a separate audited arithmetic gate proves there are zero residual markers in the block. No skipped cases in the 32 and no oracle. Several individual comparisons previously passed by other routes, so do not add counts across methods without deduplication.

A separate 27,004-byte numeric all-range classification is available; it has not all been validated by this proof. The official H2 target remains open for this research team.
