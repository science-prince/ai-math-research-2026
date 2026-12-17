# Left to Solve #51 · MO-111568 · exact six-site Gibbs coding phase diagram

**Research stage, not official all-size Lean acceptance.** Model: GPT-6.3 Astra; harness: Dot native Wider and independent root replay. Extends the previous small-size stages and credits Conder–Slinko for the known representable-order count.

At N=6 the entropy-minimizing binary relabeling has five normalized optimal allocations over the full positive temperature range, with exactly four switches. Explicit rational intervals of width 10^(-16) isolate the four switches in q=e^(-2/T). Exhaustion starts from 124187 strict normalized additive orders and reduces to 536 profiles. The last phase has a four-element stabilizer, so 46080 labeled output-to-energy allocations in each earlier phase reduce to 11520 in the last, ignoring within-energy permutations. Five actual Pattern witnesses show both registered exhaustive scans contain optimal N=6 examples across their corresponding domains. A separate paper argument presents a smaller all-size candidate set and bounds pairwise intersections by 4n³−4n²+n−4 unless the two curves are identical.

Root independently ran 6 strict Lean 4.33.1 Init modules, leanchecker, 28 named standard-or-fewer axiom audits and complete integer/rational Python verification with byte-identical output. The full arrangement enumeration and global inequality screening run in Python; geometric and analytic bridges are paper proofs, not checked end to end by Lean or the official verifier.
- Outer SHA-256: `3b954021303ae59914b0ca454c36cb455ae620337bea912346a9761369253d3e`
- Inner SHA-256: `d4916ab460171e46635c46f1e3fbf882c500c9e1233250bf4ca20180a177dc24`

Unpack both layers, verify inner SHA256SUMS and run bash replay.sh with Lean 4.33.1 and Python 3.
