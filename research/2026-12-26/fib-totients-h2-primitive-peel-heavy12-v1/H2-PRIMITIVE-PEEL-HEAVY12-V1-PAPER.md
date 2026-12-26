# Target the largest exact residual checks in the two upper V3 intervals

This is independently replayed exact arithmetic, not a new Lean proof or an official result. The twelve rows are the frozen six greatest original workload markers in each of V3's two upper intervals, not a new dataset or twelve newly solved cases. In particular n=29,204 was already verified by a different strict Lean route.

Split residual lower-side prime factors into exact least positive Fibonacci ranks. At rank r, remove the LCM of F(d) at proper divisors d of r from F(r). Remove powers of small primes and **all** independently known lower-side primes from this quotient. Residual primes divide the resulting budget. It is not necessary to identify the ranks of the known primes: a residual prime differs from every known one anyway. The known Euler factors are still paid once globally. Reusing a stripped budget both as a ceiling and for an early remainder test is essential. An unsigned AP variant uses the already established p-1 or p+1 congruence; the signed variant uses classical quadratic reciprocity at 5 to retain the correct one. Odd rank still gives the previous mod-4 restriction from the Fibonacci sum-of-squares identity.

For both variants the audit reruns every chosen rank at its exact boundary, generating the two APs by direct indices instead of the search heap and using explicit wheel divisibility rather than the gcd shortcut. Both original cutoff workload counts and all positive crossing inequalities are recomputed exactly; the output records only display approximations of rational margins.

| n | Old admitted tests | Refined unsigned early remainders | Refined signed early remainders |
| ---: | ---: | ---: | ---: |
| 29204 | 20,982 | 1,536 | 768 |
| 23869 | 11,575 | 640 | 320 |
| 29347 | 5,365 | 312 | 208 |
| 20929 | 4,828 | 456 | 152 |
| 29749 | 4,521 | 480 | 160 |
| 26389 | 4,260 | 168 | 42 |
| 22868 | 3,684 | 256 | 64 |
| 30845 | 3,542 | 192 | 96 |
| 21305 | 3,528 | 288 | 96 |
| 21163 | 3,066 | 224 | 112 |
| 19550 | 2,897 | 160 | 40 |
| 28909 | 2,725 | 34 | 0 |
| **Total** | **70,973** | **4,746** | **2,058** |

At n=23,869, the heaviest original row not yet in the strict local ledger, a separate adaptive allocation crosses with 424 unsigned exact probes or 155 signed probes. The latter margin is positive (about 4.2205980e-6); the former also has a strictly positive margin. This is a clear prioritization target for later Lean integration, not a verified runtime discount or a claim of a minimal probe allocation.

All data inputs are pinned in the replay and compact summary. Full deterministic exact JSON replay, including boundary inventories, is byte-identical across two runs; its SHA-256 is 0a0e6c6bdb8ab7009c3b174737505b93c8c53bd7bda441f78279b1ee4b1ea1fb. Running the attached Python source against the same existing pinned row/route data regenerates it. Strict original unique count is unchanged.
