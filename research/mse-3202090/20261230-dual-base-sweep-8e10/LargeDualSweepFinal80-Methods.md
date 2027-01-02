# Replay packet: bounded four-worker dual base sweep

This is the actual bounded run of LargeDualSweep.py, not a run to 10^11. The tool returned exit 2 by design on a bounded incomplete target. The wall clock cutoff was 1180 s, the final coordinator line is at 1180.119 s, and only shards 0 through 13 are certified by both engines. The reported interval is [10000000001,80000000001), which joins the previous checked cutoff at 10^10 exactly. Shard 14 has only DFS completion; its BFS timed out. All non-completions and the first and last coordinator lines are kept intact in LargeDualSweepFinal80-Actual.log. No work beyond the continuous pair prefix is used.

## Verification and replay

- Replay the four-worker scheduling with python3 LargeDualSweep.py. The deadline is wall-clock; different hosts may complete a different number of shards before the deadline.
- To independently reproduce any individual checked pair without relying on that deadline, run node LargeDualSweepDFS.js LO HI and node LargeDualSweepBFS.js LO HI with the half-open interval from the actual log. For shards 0 through 13 the digest and full totals agree. The DFS engine emits the exact rows, whereas BFS independently hashes its own rows. The orchestrator checks all DFS rows, including their boundaries, and compares each paired digest and totals.
- Audit the actual report with python3 LargeDualSweepVerify.py < LargeDualSweepFinal80-Actual.log. This only audits the existing paired result, not a replacement for replaying the engines.
- For the exponent consequence, use python3 ../20261230-split-prime-norm-exponent/SplitPrimeNormExponentAudit.py 10000000000 70000000000 80000000000 and independently node ../20261230-split-prime-norm-exponent/SplitPrimeNormExponentIndependent.js 10000000000 70000000000 80000000000. Their actual transcripts are combined in LargeDualSweepFinal80-Endpoints.log.

## Why the search covers unbounded even exponents

The prior necessary conditions restrict q to prime bases in residue class 1 mod 24 and m to 2 or 4 mod 6. An actual solution must have q^m-q in the image of X^3-X modulo every auxiliary prime tested. In particular q=-1 mod an auxiliary prime with 2 outside the image is an immediate contradiction for even m. The prefilter applies only this necessary condition.

For each tested auxiliary prime L, reducing a positive m modulo L-1 determines q^m modulo L when L does not divide q; all q in this run exceed every auxiliary prime. Both engines preserve both initial residues modulo 6. They group primes by the first nested period divisible by L-1; each extension passes exactly the tests relevant at that period and enumerates every residue that reduces to the incoming one. DFS visits compatible branches depth first; BFS constructs the surviving layer explicitly. A depth or layer with no survivor is a contradiction for all m in the two classes, not just for m below a search cap.

The primality sieve in each engine first enumerates the integers in the prescribed half-open interval congruent to 1 mod 24, and marks composite entries from each prime l>=5 up to the square root; 2 and 3 cannot divide a candidate. DFS solves the index congruence via the inverse of 24 mod l and starts the marking at or above l^2. BFS first finds the least multiplier at or above both l and ceil(block_start/l) with l times that multiplier congruent to 1 mod 24, and then increases the table index by l. Both algorithms therefore retain every relevant prime. The logs show digest agreement on all completed pair blocks.

All integers used by the JavaScript computations are exactly representable at these bounds. Segmented sieve base products are below about 10^11, and all routine modular-power products are below 5000^2. Floor or ceiling of a rational quotient in the grid remains correct: for nonintegral a/b its distance to either neighboring integer is at least 1/b, while the rounding error here is strictly less than 1/b (all numerator bounds are far below 2^52). Square-root floors in the primality bounds are exact at this scale as well: distinct integral radicands adjacent to a perfect square give a gap of order 1/sqrt(rad), much larger than the floating-point spacing, and exact squares have exactly representable roots.

## Actual certified outcome

The 14 paired adjacent shards contain 2,926 small blocks, 2,916,666,667 candidate slots, and 358,747,245 prime bases in the relevant residue. After the unconditional residue prefilter, 192,044,239 primes entered the nested tests. Zero had a surviving exponent residue. The canonical paired manifest SHA-256 is 9fd3b9f5e87aea278135d218b0d72b8ca3d15873051bdfcf63a7d296dbef7ccd.

Joining the proved prior base range and applying the paper norm bound gives a total prefix of 38,362 even exponents in the two eligible classes for all prime bases, through 115,094 and 115,096 respectively. The two exact rational interval methods agree on floor 115096 for Q=8*10^10; this replaces, not adds to, the earlier reported prefixes. The combined result is paper plus computation. This is not a Lean formalization, a check of the whole remaining cubic box, or an upstream submission.
