# Complete mathematical certificate for the registered cubic H1

**Scope:** mse-3202090.R1.H2.R3.H1, not the sibling H2 or the original all-exponent question. This is a paper argument plus independently replayed exact finite computations, not a stock Lean proof or official acceptance. The original full problem remains outside this proof.

## December 31 formal status

The [840 uniform-width analytic bound](../20261231-cubic-plain840-full-analytic/) has now passed actual pinned Lean end to end: for an even solution to the exact prime cubic equation, `q < 592,704,000`, with no auxiliary determinant or analytic hypotheses. This is a larger cutoff with a simpler formal argument than the stronger paper 675 bound. The [next-64 pilot](../20261231-cubic-init-next64-after512-lean/) brings complete Lean finite coverage to the initial 576 q-grid slots in three individually accepted files; the independent first-billion dual arithmetic replay is separate. No official stock acceptance is claimed.

## Recommended minimal replay

The [645 quantile-capacity proof](../20261231-cubic-645-quantile/) gives the newest paper cutoff **q < 268,336,125**. An exact floor-sum and the doubled phases \((-5,-3,-1,1,3,5)\) replace the coarse coordinate bound with a quantile capacity inequality. The strict rechecked scalar budget removes 1,633,782 q-grid slots (about 12.75%) from the prior paper interval, without a new q sweep or new full Lean coverage.

The [joint transport 675-radius argument](../20261230-joint-transport-675/JointTransport675.md) gives the previous strict paper bound **q < 307,546,875**. It uses the same selected determinant columns and replaces independent polynomial and exponential peaks by a joint bound. Its [two exact arithmetic replays](../20261230-joint-transport-675/README.md) are archived. The [integral-free discrete row bound and capacity simplification](../20261230-cubic-675-integral-free-potential/README.md) is an alternative for the same 675-radius argument, not a new cutoff or a complete Lean proof.

As an independently replayable alternative, the [bivariate 750-radius argument](../20261230-bivariate750-cubic-closure/Bivariate750CubicClosure.md) gives the strict analytic bound **q < 421,875,000**. It combines the same nonzero minor and exact norm with distinct-pair bivariate coefficient vanishing and an improved polynomial estimate from the actual selected columns. See its [exact arithmetic replays](../20261230-bivariate750-cubic-closure/README.md).

The archived [portable low-base dual replay through one billion](../20261230-low-base-dual-portability/README.md) covers that entire interval without any obligation to rerun the larger historical sweeps: 42 matched blocks, 6,354,932 relevant prime bases, zero surviving exponent classes, and 23.553 seconds in the recorded two-worker run. No new finite sweep was performed for the smaller bound.

The [one-variable 1000-radius argument](OneBillionCubicClosure.md) remains an independent analytic variant giving q < 1,000,000,000, with its two exact arithmetic replays and actual logs. Neither route is a full kernel or stock proof.

## 1. Exact registered statement and odd branch

The [official parent source](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-3202090.R1.H2.R3.lean), observed Git blob `f95665cffb41a1df7339fb7e8b39c790b3473124`, defines H1 and proves `local_test`. In H1, p is floor cube-root(q^m)+1, p and q are distinct odd primes, m>=14, gcd(3,m)=1 and m is not 1 modulo 6. Consequently q^m<p^3 and p,q are coprime. The latter facts, the given divisibility and size hypotheses, and failure of the desired noncongruence give the exact cubic equation

    p^3-p=q^m-q

by `local_test` with n=3. Thus it suffices to exclude solutions of this equation with those prime and exponent conditions. The other premises may be ignored.

If m is odd, the result is already provided by science-prince's [merged official #294676](https://github.com/lefttosolve2/open-math-agents/pull/294676); `oddExp` in the [exact merged source](https://github.com/lefttosolve2/open-math-agents/blob/343ffb38078b762981b0230fee2b48e7479a3623/reductions/mse-3202090.R2.lean) (Git blob `90911ccf1ea6ca3b6e274ce5bb3db5267db3344e`) classifies the odd cubic case as (13,3,7), excluded by m>=14. A [separate elementary paper bridge](../20261230-odd-cubic-closure/README.md) is already present; no new odd theorem or novelty is claimed here.

## 2. Even branch: direct absolute bound

For even m, the equation forces q=1 mod 8 (as p odd), hence q is not 3, and then q=1 mod 3 by reducing modulo 3. Thus q=1 mod 24. Since 3 does not divide m, the two exponent classes are 2 and 4 modulo 6.

The new [direct simultaneous determinant proof](DirectSimultaneousCubicClosure.md) excludes every q>=6000^3=216000000000, without restrictions on the size of m. It works with the actual cubic unit (beta-s)^m/(p-beta); it does not use a fundamental unit, a regulator, the older index restriction, Chebotarev, or a black-box linear-form estimate. A single interpolation minor is proved nonzero, analytically bounded at all three conjugate embeddings, and compared with its exact rational norm denominator. Two short independently implemented arithmetic replays certify all numerical margins:

    python DirectSimultaneousCubicClosure.py
    node DirectSimultaneousCubicClosure.js

The [earlier 6700.5-bound route](SimultaneousConjugateDeterminant.md) is an optional alternate parameter derivation, not a proof dependency. The later third paired sweep and any further runs are unnecessary for the new bound.

## 3. Exact base coverage usable at arbitrarily large m

For each auxiliary prime ell and base q, the necessary test is q^m-q mod ell in the complete image of x^3-x on F_ell. If ell divides q+1 and 2 is not in that image, then all even m are immediately impossible for q. When ell=q the test is tautological; the low replay explicitly skips this case. Otherwise a test depends only on m modulo ell-1 by Fermat.

The implementations start with classes 2,4 modulo 6, and lift to all classes at each divisible larger period. If lcm stage P is a multiple of the preceding period D, classes e are lifted to e+jD for every 0<=j<P/D. Each auxiliary prime is used only once its period ell-1 divides the current period; the last lift goes through 6983776800. Exhaustive DFS and independent BFS agree on an empty surviving set for every listed prime base. The finite residue classes therefore exclude all positive even m with those congruences, not merely m below the final period or any finite bound. Every prime on the q=1 mod 24 grid is retained by the segmented primality markings. There is no eligible prime below 25.

For the broader 6000-radius route, the following half-open intervals are contiguous; only the first row is required by the recommended 675-radius route (or the alternate 750- and 1000-radius variants). All counts below are exactly prime q with q=1 mod 24, not all odd primes.

| Half-open interval | Relevant primes checked | Survivors | Matched manifest SHA-256 | Replay entry |
|---|---:|---:|---|---|
| [25,1000000001) | 6,354,932 | 0 | `de5dd83ffa19892be522eeb244bc5e915a37eafd463b7ac289564f813c7fdbbc` | [Portable low DFS+BFS raw and replay](../20261230-low-base-dual-portability/README.md) |
| [1000000001,10000000001) | 50,521,668 | 0 | `2e25b0dd16db6f70b71a657d1a1407f27de34479c6260cc73d30e659ad0898c6` | [Original two engines and 375-block prefilter audit](../20261230-paired-remainder-and-base-sweep/ExtendedPrimeBaseWheelAudit.md) |
| [10000000001,80000000001) | 358,747,245 | 0 | `9fd3b9f5e87aea278135d218b0d72b8ca3d15873051bdfcf63a7d296dbef7ccd` | [80-billion matched-prefix audit](../20261230-dual-base-sweep-8e10/README.md) |
| [80000000001,88448270254) | 41,975,750 | 0 | `2a26bd0a2fe8f667fc0ac2433377db76a57ec5285910e28fa4fb63b7189554dd` | [Target gap, raw DFS reuse and fresh BFS](../20261230-unit-index-one-reduction/TargetIndexThreeDualSweep-Methods.md) |
| [88448270254,153448270254) | 318,555,632 | 0 | `c5ab60f39c1138d5ab8c6582d68c23959ec010ea973c1864941fd8c48b8b04ef` | [First continued paired sweep](../20261230-contiguous-base-sweep-153448270253/README.md) |
| [153448270254,238448270254) | 408,767,976 | 0 | `bf770356982cf4aa1e7e436db46e341e546af5e271c84348d45fd1948ac3036d` | [Second continued paired sweep](../20261230-contiguous-base-sweep-238448270253/README.md) |

This is a disjoint total of 1,184,923,203 relevant primes and zero unresolved candidates, extending beyond the strict new upper bound. Completeness does not rely on the original pre-December-30 low source, the isolated high-end pilot, any single unfinished or unmatched shard, or any third/fourth high continuation. Chronological budgeting and matched-prefix audit programs are in each linked directory. The displayed manifest digest in a given interval is that implementation family's archived serialization (either ordered block records or its paired manifest), not one common format across all intervals. Run `python CubicCoverageJoin.py` to check the arithmetic joins and counts against this manifest table; its stdout is included. This short check does not itself rerun the large residue sieves.

## 4. End-to-end conclusion and limitations

A contradiction to H1 yields the exact equation by the existing registered equivalence. The known odd branch handles odd m. An even m is in classes 2,4 modulo 6 and forces q=1 modulo 24; the direct determinant places q below 216000000000, and the full grid certificate covers every such q. More simply, the quantile-capacity bound places q strictly below 268,336,125, already covered by the portable first interval. Hence no permitted counterexample remains.

The later 840 analytic route is kernel checked end to end, but the exact registered theorem's large finite base computation and official packaging have not passed Lean together. No official submission or acceptance is claimed. This archive distinguishes the mathematical proof from formal proof status and from the unresolved higher-exponent target.
