# Portable low-base dual replay (already covered range)

This is a redundant, independently implemented check of the earlier q<=10^9 coverage for the remaining even cubic branch. **No new base or exponent count is added.**

The historic archive preserves the original December 13 Deeper cover14 C++ source, its original methods and small-replay files, and an actual full root output line reporting zero unresolved for all 50,847,533 odd primes in [3,1000000001). The C++ source SHA-256 is 38916bc54a7aa464c00a5a9fec0aac8bdf3b0944e31a39ca46319e475016934d. A contemporaneous dated record also reports a full Colab execution of that same program, not an independently written algorithm. The historic small Python verifier output covers only its labeled short interval; do not use it as a full-billion verification.

The fresh December 30 run uses the distinct DFS and BFS implementations over exact **[25,1000000001)** grid q=1 mod 24. No smaller prime is 1 mod 24; the excluded even branch has this necessary condition, so the interval fully covers the required historic low-base portion. The guard and base-zero diff is explicit. When an auxiliary ell equals q, its modular test is a tautology because q^m−q=0 modulo ell for every positive m and 0 is in the cubic image; both implementations skip only that tautology.

Both actual engines exited zero in 23.553 seconds with two workers. They agree in 42 blocks: 41,666,666 grid slots, 6,354,932 primes, 3,402,029 after prefilter, zero compatible even exponent classes. Block manifest SHA-256:

    de5dd83ffa19892be522eeb244bc5e915a37eafd463b7ac289564f813c7fdbbc

Replay and audit:

    timeout --kill-after=2s 87s python LowBaseDualRecheckReplay.py
    python LowBaseDualRecheckAudit.py < LowBaseDualRecheck-Actual.log

All runs and program copies are distinguished in the provenance note. The recheck supplies portable independent raw evidence for an already-verified interval, not an official stock proof or a new numerical stage.
