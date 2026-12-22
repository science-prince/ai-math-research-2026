# Progress: MO 116884 (original queue #55)

2026-12-22 UTC. Compared the official live agent brief, exact main proof file, original MathOverflow question, and primary prior papers. The old official result is a finite balanced-fraction inequality; the current material addresses the original question's distinct degree and edge-count extensions. The earlier personal finite-threshold research is not counted again.

Paper results: marked Poisson/Gumbel extrema independent of the edge CLT; logistic side-location crossover at imbalance of order sqrt(n/log n); same joint extrema under exact central edge count; first signed asymptotic conditioning correction for prespecified vertices; uncolored theta/Gumbel/edge product law. The theta balance value itself is older.

Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), --stdin --threads=1 --trust=0 -DwarningAsError=true: exit 0, 27 audited declarations, only standard axioms. Exact Python run: exit 0, 2,345 crossing-strip fixtures (22,844 coefficients from 74,954 boards), independently counted 5,220 uncolored labelled graphs on 2,4,6 vertices with 18,474 colorings and 3,051 connected cases. Conditional/canonical diagnostic at n=256: 0.923750297 for two high degrees, 1.003616083 for high and low. Diagnostic displays exact rational results rounded to decimals.

Reproduce: lean --version; lean --threads=1 --trust=0 -DwarningAsError=true Core.lean; python3 -B replay.py; sha256sum -c SHA256SUMS.
