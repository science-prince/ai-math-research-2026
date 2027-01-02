# Norm gaps for the q-divisible cases

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30.

The [main paper proof](QDivisibleBranches.md) builds on the [trace and adjugate reduction](QDivisibleTraceAndAdjugate.md) for the remaining even [registered branch](https://lefttosolve.com/p/mse-3202090.R1.H2.R3.H1). Here n=N(eta−s)/q is an integer and q|n is an extra hypothesis.

- **Negative sign:** A new combination of split-prime congruences produces an odd multiple of 3q. This forces n>1.499 q² and excludes this conditional branch up to m=338676.
- **Positive sign:** An exact trace gives a cubic power relation for a fundamental unit. A simple-root argument excludes total ramification, forcing an impossible cube of a unit. This gives n>0.249 q³ and excludes this conditional branch up to m=442971.

Exact rational endpoint replays:

    python QDivisibleBranchesEndpoints.py
    node QDivisibleBranchesEndpoints.js

Both exited zero and gave the same exact endpoint brackets. **The unconditional total remains 92,907** from the [bounded-quotient stage](../20261230-exact-order-bounded-quotients/README.md): the cases with q not dividing n are not resolved here. This is paper-stage work and not a new Lean proof or official stock submission.
