# High-end dual modular-sieve pilot (noncontiguous)

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. This benchmark checks the one-billion-width integer interval [1377935720698,1378935720698) immediately below the strict Laurent bound on q. **It does not extend the continuous verified range** Q=88448270253 and does not alter the total excluded prefix of 100,112 eligible exponents.

The exact prior primality/DFS and primality/BFS engines are retained; only their numerical input guard (and the DFS error message) was updated after the actual initial guard refusal. The [exact diff](HighEndPilotGuardDiff.txt) isolates the change. The widened guard is 1378935720698, the ceiling of 11031485765581/8. The largest base prime is below 1175000, all sieve or quotient numerator products are below 1381000000000 < 2^52, and the floating floor/ceiling and square-root margins from the earlier method remain valid. No modulo exponent, local-prime or primality-sieve logic changed.

Both actual runs exited zero in a coordinator wall time of 21.547 seconds on two workers. They matched all 42 blocks: 41,666,667 prescribed grid slots, 4,474,193 primes, 2,394,864 bases after the unconditional prefilter, and zero surviving even exponent classes. Block manifest SHA-256:

    4d8f91feab16e7e781434ba6951f6483635239ecaa5a1965d188f27529404fc0

Commands:

    python HighEndPilotReplay.py
    python HighEndPilotAudit.py < HighEndPilot-Actual.log

The replay is in-memory and the audit checks actual endpoints, contiguity, the arithmetic margins, all paired totals, and the block hash. This is not an upstream stock run or a solution of the remaining base interval.
