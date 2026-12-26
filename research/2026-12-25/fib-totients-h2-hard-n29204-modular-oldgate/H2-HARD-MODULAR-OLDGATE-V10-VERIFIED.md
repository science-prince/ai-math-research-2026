# Actual n=29,204: original small-coprime predicate verified

WiderOldSmallGate29204V10.exactOldSmallGate proves the original V75 smallCoprime predicate for the unchanged n=29,204 row, with the exact cofactor identity. It combines the separately verified V7 direct theorem and thirteen modular blocks, and the exact V9 bounded prime-list proof. The successful three modules took 3.052 s, 4.428 s, and 2.021 s under Lean 4.33.1 with --trust=0 --threads=1. The V10 composition peaked at 2,184,232 KiB, EXIT 0 with no diagnostics or guard. All three V10 audit names used the standard axioms only. The 22,632-byte module has SHA-256 b6563876a2beb38571d7a305c9d83cd28ce8f92003d175e61a24e91a9d12e44e.

The measured 9.501-second sum of the three successful per-target modules excludes the shared 4.040-second V4 generic compilation. It is not a direct speedup benchmark: the original complete-row V1 stopped at 28.157 seconds before the old small-coprime gate, under a different resource cap, with no baseline completion. The separately labeled V5/V6/V8 logs are failures, not alternative proofs.

**Scope:** genuine original predicate and cofactor identity for one hard row. The original wheel and final inequality remain to be checked and composed. There is no whole n=29,204 comparison, new H2 case, stock acceptance, or submission credit yet; contiguous strict coverage is still 6,304.
