# Same product bound, stronger candidate-composite filter

Paper and exact arithmetic only. No new strict Lean case, acceptance, score or submission is claimed.

For the primes p > 1,001 in the Euler tail, p is coprime to every product of primes at most 1,001. Consequently the finite candidate streams may keep only terms coprime to the product of all primes up to a selected limit 13, 47, or 1,001, without losing a single actual Euler factor. A stronger wheel filter produces a subset of the old candidate union. Its i-th smallest term can only increase. Under the same product budget, the maximal admissible number of prefix factors can only fall. The same product of 1−1/q is a valid, now potentially stronger lower bound. This uses no external primality oracle for accepted candidates.

Same 314 difficult normalized rows, exact comparisons:
* Through 13: 14 alternate proofs by integer arithmetic; 4 true residual markers; 12 also clear the simple reciprocal-sum bound.
* Through 47: 35 alternate proofs; 14 true residual markers; 28 also clear the reciprocal-sum bound.
* Through 1,001: 50 alternate proofs; 23 true residual markers; 45 also clear the reciprocal-sum bound.

Here “true residual marker” means original route code 255, distinct from rows already handled by a higher-wheel ordinary code. The three success sets are strictly nested, independently verified by replay. At n = 30,404, still outside the local contiguous Lean range, the crude factor-count cap 2,136 drops to 1,027 under the larger wheel. No residual in the present V32 interval is among the new replacements, so this does not change its validation plan. The only already checked concrete Lean instance of this new style at the time of this note is separately recorded n = 18,151 with the through-13 wheel.
