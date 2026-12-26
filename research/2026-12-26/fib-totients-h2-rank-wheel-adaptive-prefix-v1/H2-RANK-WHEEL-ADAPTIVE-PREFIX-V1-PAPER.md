# Adaptive low-candidate exclusions for the Fibonacci Euler tail

This is a mathematical argument and an exact computation, not a Lean result for the listed candidates, an increment in the strict case count, or an official verdict.

For fixed m, start with the previously proved rank-dependent candidate union after sieving by primes through 1,001. True primes p > 1,001 dividing F(m) are all present in it. Before taking the sorted minimum-product prefix, inspect only the first K distinct candidates. Remove q precisely when the exact integer F(m) mod q is nonzero. In particular no actual large prime of F(m) is removed. The filtered set still contains all true factors, so the sorted minimum-product bound applies verbatim to its first sufficiently many retained candidates. The existing smaller cardinality cap is also valid if reached first.

An optional independent refinement divides the budget by S, the product of distinct prime factors of F(m) at or below 1,001. Every true distinct large-prime product P is coprime to S and SP divides F(m); therefore P ≤ floor((2^floor(7m/10)−1)/S). This bound only replaces the older crude integer budget. Comparisons are made by exact numerator/denominator multiplication, not floating point. A tested composite q need not divide F(m); deleting it only on nonzero remainder deliberately keeps some composites as a safe overestimate.

| K exact prefix probes at most | Passes, original budget | Original code 255 among passes | Passes, both refinements | Code 255 with both |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 50 | 23 | 50 | 23 |
| 8 | 67 | 37 | 67 | 37 |
| 16 | 86 | 54 | 86 | 54 |
| 32 | 113 | 71 | 114 | 72 |
| 64 | 154 | 110 | 154 | 110 |

The reference set is the same 314 frozen hard rows, some with alternatives already known. Enumeration is deduplicated, and current exact success sets are nested. Three of V33's four marker rows and six of V34's seven marker rows have alternative exact numeric proofs at K = 64. These are prospective proof substitutions for expensive enumeration, not missing-case credits and not necessarily smaller or faster in the Lean kernel.

Reproduce with Python 3 using the same pinned route bytes and prior wheel experiment files. The companion summarizer validates the old baseline, monotonic sets, each digest, tested prefix lengths and advertised counts; it writes a compact record that pins the full retained output and a canonical digest independent of the elapsed wall time.
