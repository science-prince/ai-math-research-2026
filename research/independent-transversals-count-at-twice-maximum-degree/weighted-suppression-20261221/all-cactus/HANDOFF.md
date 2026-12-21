# All-cactus exact checkpoint

**Theorem.** For parts of width 2d and maximum degree at most d, the weighted and integer counts satisfy at least 2d^n if the interaction graph of parts is a cactus (each edge belongs to at most one simple cycle). A connected cactus with at least two blocks has at least (9/4)d^n; disconnected components multiply. This covers arbitrary non-pendant cycles in the cactus, unlike the separately frozen flower-only stage. It is not the full open conjecture.

The proof inducts on the cactus incidence tree, with the root conditional branch envelope (3/4)(2-s) in each individual bridge/cycle branch. The exceptional single adjacent mark on a cycle of length at least 4 uses the prior frozen weighted path suppression; the sole marked triangle has a direct retained-count inequality. Every degree condition concerns the original graph on actual partitioned vertices, not only the quotient. The graph-level proof and arbitrary real degrees are paper-side.

This checkpoint uses the prior frozen archive `/tmp/transversals-weighted-triple-verified.tar.gz` (SHA-256 `92ff6dfa7b5d500fafdff9692480ea73f1f7a2279579f5ae975d988ebb4d1597`), on the same priority queue in `transversals-averaging/`. The narrower tree/unicyclic-flower snapshot was not modified.

Replay here:
1. `node check_cactus.js` verifies 1,133 templates, 14,632 oriented block branches, and 73,178 fixed root choices. Independent exhaustive comparisons check 270 whole graphs and 1,080 rooted branches. See VERIFICATION.txt for coverage and the three tight rows.
2. `../../../toolchain/lean-4.33.1-linux/bin/lean CactusArithmetic.lean` checks four scalar inequalities, not this entire cactus induction or any official OMA statement.
3. `sha256sum -c SHA256SUMS`.
