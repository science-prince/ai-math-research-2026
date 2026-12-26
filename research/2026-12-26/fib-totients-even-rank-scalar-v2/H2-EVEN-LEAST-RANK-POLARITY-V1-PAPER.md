# A 2-adic improvement in the signed Fibonacci rank filter

This is a classical-identity-based candidate filter and an exact finite arithmetic application. It is not a new Fibonacci identity, a general factoring algorithm, a Lean proof, or an official proof of a child.

Let an odd prime p>5 have least positive Fibonacci rank r. Over the base field in the split case and the quadratic field in the nonsplit case write α,β for the distinct nonzero roots of X²−X−1. Then αβ=−1. The usual Fibonacci identity with α−β invertible gives α^r=β^r; r is the order of α/β. Frobenius fixes α in the split case and swaps α,β in the nonsplit case. Therefore r divides p−1 in the split case and p+1 in the nonsplit case. Also α^(p−1)=1 in the split case and α^(p+1)=−1 in the nonsplit case. The split sign is the classical quadratic-residue sign at 5 (p mod 5 in {1,4}).

If r=2k, leastness rules out α^k=β^k. So α^k=−β^k by odd characteristic, and α^r=−(αβ)^k=−(−1)^k.
* For k odd, α^r=1. Nonsplit is impossible (raising to the (p+1)/r power would give 1 instead of −1). Only the positive progression p≡1 mod r remains.
* For k even, α^r=−1. Split requires (p−1)/r even, and nonsplit requires (p+1)/r odd. The signed progressions become p≡1 mod 2r and p≡r−1 mod 2r respectively.
* For r odd, the earlier coprime Fibonacci sum-of-squares identity still forces p≡1 mod 4. The earlier signed two progressions stay unchanged.

An alternate base-field derivation avoids treating the split algebra as a field in Lean. Write A=F(k), B=F(k+1) modulo p. Since F(2k)=A(2B−A) and A≠0, A=2B. Cassini says B²−BA−A²=(−1)^k; the same expression is −F(2k+1) since F(2k+1)=B²+A². By the Fibonacci addition law, for r=2k, F(rj+1)=F(r+1)^j modulo p. The neighboring scalar is +1 in the split case and −1 in the nonsplit case from the same Frobenius computation; this gives precisely the parity constraints above. The Lean drafts for the scalar and congruence steps are separate until an actual trusted compile.

**Replays.** The smallest first-return ranks for all 666 primes 7≤p≤5000 were independently computed by direct modular recurrence; all obeyed the new lists (222 odd, 222 two mod four, 222 zero mod four). On the identical prior 12 largest old-workload rows, independently enumerating every chosen boundary by AP indices and exact divisibility preserved all 12 positive crossings. Uniform early signed remainder probes fell 2,058→1,054. Old route admitted 70,973 tests; unsigned rank-budget method 4,746. These are precisely counted workloads, not compiler speed measurements. No new strict comparisons are counted; e.g. n=29204 is already in the strict ledger.

For the still-unverified n=23869, the earlier constrained optimal allocation was 155 signed probes. Under the refined residue law, certified fixed-family optimum falls to 109, with strictly positive exact gap (display approximation 4.232370270048982e−6). The same 20 least-rank groups and the 0..64 prefix options constrain this claim. All lower reachable costs have a rigorously rounded upper bound at/below the target; the selected allocation crosses on a separate exact rational replay.
