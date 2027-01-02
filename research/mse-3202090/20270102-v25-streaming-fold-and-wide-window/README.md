# Local streaming-fold and wider-window kernel controls for finite H2

V25’s ordinary recursive descending fold is formally equal to the direct list predicate, which is mathematically/audited equivalent to the legacy folded atlas check. The kernel reported the standard permitted axioms on the abstract link. The same concrete 32 atlas primes and 77,330 half-image test points all checked successfully in the three implementations below. This first scoped comparison used distinct proof files with exactly equal mark inputs; a same-import reverse-order measurement is a separate gate.

| Concrete check | Exit | Wall seconds | Profiled type checking seconds | Peak sampled KiB |
|---|---:|---:|---:|---:|
| Legacy list fold | 0 | 43.533 | 39.9 | 4,528,172 |
| V21 direct list fold | 0 | 40.744 | 32.5 | 4,165,808 |
| V25 descending streaming fold | 0 | 22.589 | 17.0 | 3,683,188 |

Exact V25 stream-only full source: 1,788,467 bytes SHA-256 `6264c677e003f3335fdb97e7b985c68b7787406c238f5fc1645fc279ae690799`, stored losslessly here. All 650 folded mark values and the full 33-window production section are unchanged; only the way each folded atlas decision is certified changes. The unchanged original **linter** returned `ok: true` on this exact draft. This is not a full Lean or original stock verdict. No robust full-runtime estimate is inferred from 32 marks.

A separate actual local wider-window diagnostic (not selected in the V25 stream-only proof) is also preserved: interval starts at 7,536,640 and has width 327,680, all 120 legal phases, 1,930 exact retained rows. Its typed exact close passed with the three standard axioms in 31.854 s, peak 5,497,864 KiB. It is a different absolute interval from the earlier 262,144-wide controls, not a matched speed or stock-machine memory claim.

V19's complete original run reached the real timeout (immutable public stage `86e63909abd4d4470f938eef106cf6ec616b0ba5`). No new original stock run, official H2 submission, pending official acceptance, or full MSE claim is made by this stage.
