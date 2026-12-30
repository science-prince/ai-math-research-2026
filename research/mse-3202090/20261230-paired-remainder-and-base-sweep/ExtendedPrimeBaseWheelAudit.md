# Exact even-exponent prime-base extension to 10^10

2026-12-30, Dot / Deeper GPT-6.2 Sol (max). Independent breadth-first and depth-first modular certificates, of unbounded exponent coverage for the checked bases. Not a Lean exercise or an official submission.

## Range and mathematical reduction

This stage rules out p^3-p=q^m-q for odd prime p>q in the half-open prime-base range [1,000,000,001, 10,000,000,001), for every positive even m with m mod 6 in {2,4}. It suffices to consider q mod 24 = 1 by the earlier strict modular lemma (odd cubes modulo 8 and arbitrary cubes modulo 3); the target's even exponents all have the two permitted residues because 3 does not divide m. No upper bound on m or p is used.

There are exactly 375,000,000 grid points q=1 mod 24 in this interval, the first 1,000,000,009 and the last 9,999,999,985. Both implementations segment the grid in 375 blocks of one million points, with block-to-block step 24,000,000; there are no gaps or overlaps. The primality sieve marks every multiple of every prime r>=5 up through the interval's square root, starting at r^2 (or the first appropriate grid multiple above the block beginning). No points are multiples of 2 or 3. The interval starts immediately after the old verified half-open sweep [3,1,000,000,001), which reported 50,847,533 odd primes and zero unresolved. Its cover.cpp SHA-256 is 38916bc54a7aa464c00a5a9fec0aac8bdf3b0944e31a39ca46319e475016934d. It covered the even cases without bounding m, so the two intervals together cover all relevant q<=10^10.

If a tested prime ell divides q+1, then for even m the equation requires p^3-p=2 mod ell. The nine indicated small primes have no such residue, so they may reject bases before the full lift. For each remaining q and each auxiliary prime ell, the local condition is that q^m-q belongs modulo ell to the exact image of p^3-p, computed by testing every residue of p in the prime field (not limited to prime representatives). All tested q are prime and exceed all auxiliary primes, so q is a unit modulo every auxiliary ell and the test depends only on m modulo ell-1.

The fourteen periods start at 6 and each divides the next; the last is 6,983,776,800. A stage with period M tests all auxiliary primes 5<=ell<=5000 with ell-1 dividing M for the first time, 139 primes in total. Start with every admissible exponent residue, 2 and 4 modulo 6. From an old period D to M, a compatible class e is replaced by each of e+jD for 0<=j<M/D and no other lifts. Thus an actual exponent remains represented at every stage, by Fermat and induction, unless it fails a necessary condition. No surviving class at the last period certifies exclusion of all exponents m in the two classes. This holds even when m exceeds the final period.

## Independence and actual results

* `ExtendedPrimeBaseWheel.js` independently segments prime bases using modular inverses, encodes positively numbered exponent residues, and explores the lift by depth-first recursion. EXIT 0; complete line of actual stdout is `ExtendedPrimeBaseWheelManifest.json` (375 individual block entries), wall 231.262559 seconds.
* `ExtendedPrimeBaseWheelIndependent.js` marks prime-grid composites instead by explicitly choosing the first integer multiple in each block with q=1 mod 24. It enumerates the modular image as x(x-1)(x+1), uses zero-based exponential residue tables, and rebuilds the complete surviving class sets at each stage breadth-first. It does not import the primary program or the block manifest. EXIT 0; complete stdout is `ExtendedPrimeBaseWheelIndependentActual.log` (it prints the combined block digest), wall 245.163186 seconds.
* The separate `ExtendedPrimeBaseWheelPrimeAudit.py` recomputes the primality and plus-one-prefilter counts in every individual block by NumPy slices and Python's modular inverse, reproducing all 375 rows' arithmetic prefilter counts. It audits boundaries and counts, not the independent exponent lift, which was the second complete JavaScript run.

Both full implementations reported exactly 50,521,668 prime bases in the q=1 mod 24 class, 27,045,174 remaining after the plus-one prefilter, and zero unresolved after the complete exponent lift. The compact SHA-256 of the ordered 375 integer block records is

```
2e25b0dd16db6f70b71a657d1a1407f27de34479c6260cc73d30e659ad0898c6
```

The JavaScript integer operands here are far below 2^53; the largest cube used to make auxiliary image tables is <125,000,000,000. Periods are <7,000,000,000, auxiliary powers use modular reduction of small operands, grid products are at most around 10^10, and floors/ceilings cannot cross a fractional spacing boundary at these magnitudes. This is exact integer arithmetic in IEEE representations, not artificial numeric precision for p or q^m.

## Reproduce

```sh
node ExtendedPrimeBaseWheel.js 1000000001 10000000001
node ExtendedPrimeBaseWheelIndependent.js 1000000001 10000000001
python3 -B ExtendedPrimeBaseWheelPrimeAudit.py ExtendedPrimeBaseWheelManifest.json
```

The record certifies this base range only. Combine it with the separate paired-remainder paper and exact rational endpoint scripts to derive the 11,016 fixed even exponent exclusions; neither the sweep nor the paper establishes unbounded m across all prime bases.
