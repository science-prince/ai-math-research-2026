# OEIS A362527: exact periodic upper envelopes for the greedy prime sequence

**Scope.** This is a research archive for the large-gap side [R2.H2](https://lefttosolve.com/p/oeis-a362527.R2.H2). It gives an all-index upper bound for the sequence and a stricter necessary location for a repetition. It does not prove that repetitions never occur, does not extend the known `2^32.5` finite check already described in [OEIS A362527](https://oeis.org/A362527), and is not a stock-checked official submission.

Write `a₁=2` and `a_{n+1}` for the largest prime at most `a_n+n`. For every `n≥8`, the exact residue-wheel bound below gives

**`a_n ≤ n(n−7)/2 + 44`.**

The exact main [R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/9a204fe85f115350fc6370c25a252aa093fb3b7d/reductions/oeis-a362527.R2.lean) already proves a parity bound and the record-gap deadline. If any repetition comes from a prime gap `g>2048`, its left endpoint must now satisfy

**`p = a_(g−1) ≤ (g−1)(g−8)/2 + 44 = (g²−9g)/2 + 48`.**

The earlier necessary region for even `g` was `p≤3+(g−2)²/2`, so this reduces the endpoint cap by `(5g−86)/2`. Its requirement that the gap is a strict record remains in force. No claim is made for the whole unresolved case.

## The extremal wheel process

For an even integer `W` with all prime factors at most 19, let `P_W(t)` be the largest integer at most `t` that is coprime to `W`. On the integers it is monotone and satisfies `P_W(t+W)=P_W(t)+W`. From the explicit first eight prime values, `a₈=23`, and the prime sequence is nondecreasing (the current prime stays eligible). In particular every later term is coprime to every such `W`.

Set `b₈=23` and `b_{n+1}=P_W(b_n+n)`. By induction `a_n≤b_n` for every `n≥8`: indeed `a_{n+1}≤P_W(a_n+n)≤P_W(b_n+n)`. Moreover, this `b` is the exact pointwise maximal sequence obtainable by retaining only the initial value, the same step cap, and the requirement that each later term be coprime to `W`. The maximal choice is pointwise dominant because the next-step function is monotone.

Define wheel loss `d_W(t)=t−P_W(t)` and accumulated loss `L(n)=∑_{i=8}^{n-1} d_W(b_i+i)`. Loss is nonnegative and depends only on `t mod W`. With state `(n mod W,b_n mod W)` the update is deterministic. Every `W`-step block restores the same phase `n mod W`; the block map on `b_n mod W` eventually repeats. A repeated state certifies an exact periodic tail for the step losses, not merely approximate convergence. In a cycle of length `q` and total loss `s`, put `c_W=s/q`. Then the quantity `c_W(n−8)−L(n)` is periodic on the eventual tail, since it gains exactly zero on a full cycle. Its maximum `β_W` is attained during the transient and one full subsequent cycle.

There is a useful stability fact about the method: `c_W` does not depend on the starting residue at a fixed start phase. Both the translation identity and monotonicity hold at every step; shift either starting integer by a multiple of `W` to bracket the other between it and its translate by exactly `W`. The two trajectories then remain within a bounded difference, which also bounds the difference of their cumulative losses. Thus they have the same asymptotic average loss. Similarly if `W` divides `W'` and a common seed is used, every `W'`-allowed point is `W`-allowed, so `c_{W'}≥c_W`. These are properties of the wheel relaxation, **not** asymptotics asserted for the prime sequence.

## The exact orbit receipts

The independent C++ computation uses absolute integers and a direct gcd search, not the JavaScript residue distance table. They agree on all eight exact transient/cycle traces, complete cumulative losses, and the position and value of each maximum. These are checked finite certificates for an all-order inequality:

| Wheel | Transient blocks | Period | Cycle loss | Mean loss | Maximum mean shortfall |
| :-- | --: | --: | --: | --: | --: |
| 2 | 0 | 2 | 1 | 1/2 | 1/2 |
| 6 | 1 | 6 | 9 | 3/2 | 2 |
| 30 | 1 | 60 | 120 | 2 | 12 |
| 210 | 2 | 210 | 525 | 5/2 | 221/2 |
| 2,310 | 4 | 2,310 | 5,775 | 5/2 | 89/2 |
| 30,030 | 7 | 60,060 | 180,180 | 3 | 5,035 |
| 510,510 | 1 | 1,021,020 | 3,063,060 | 3 | 40 |
| 9,699,690 | 1 | 19,399,380 | 58,198,140 | 3 | **25** |

For the last wheel `W = 2·3·5·7·11·13·17·19`, the orbit over successive blocks is
`23 → 4,849,399 → 9,699,233 → 4,849,399`.
The three block losses are respectively 29,099,539; 29,099,081; 29,099,059, whose last two losses sum to `3·19,399,380`. The largest shortfall relative to linear loss (3(n−8)) is exactly 25, attained at `n=37`. The envelope sum is thus
`a_n≤b_n=23+binom(n,2)−binom(8,2)−L(n)≤binom(n,2)−5−3(n−8)+25`,
as claimed. The coefficient and intercept are exact for this pointwise wheel bound, not claimed sharp for actual primes.

## Reproduce

```sh
node wheel_envelope.js
g++ -std=c++20 -O3 -Wall -Wextra wheel_envelope_independent.cpp -o /tmp/wheel-replay
/tmp/wheel-replay
python3 -I compare_receipts.py wheel-envelope.actual.log wheel-independent.actual.log
```

Both exact sources, raw actual logs, and their independent comparator are included. See the upstream R2 reduction and the OEIS entry for the prior record-gap/finite scope. The wheel argument and computations in this supplement do not use a prime distribution conjecture.
