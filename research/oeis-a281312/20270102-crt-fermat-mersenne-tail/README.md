# A281312: exact CRT sieve for the remaining Fermat–Mersenne indices

**Scope.** The missing implication in the A281312 reduction asks whether `F_t=2^(2^t)+1` and `M_(2^t+3)=2^(2^t+3)−1` can both be prime. This archive **does not solve the implication**, does not close the four exceptional small indices, and is not an official Lean submission. It gives a strictly stronger, rigorously computed necessary periodic restriction in the infinite tail. Exact fractions below are densities of *sieve survivors*, not asserted densities of actual primes.

The [first wheel reduction](https://github.com/lefttosolve2/open-math-agents/blob/b2295596273515e32662b5fb237d08d7ab6a0989/reductions/oeis-a281312.R1.H1.R1.lean) and [its additional nine-class sieve](https://github.com/lefttosolve2/open-math-agents/blob/b2295596273515e32662b5fb237d08d7ab6a0989/reductions/oeis-a281312.R1.H1.R1.H2.R1.lean) supply the eighteen old classes. Their combined exact survivor density is **24.5212590864%**. The two new exact independent implementations certify **17.9881197238%** after the expanded sieve: a reduction of **6.5331393626 percentage points**, or **26.6428%** of the old survivor set. The exact saved certificate has 118 classes after removing pairwise containments; its numerator and denominator are recorded in the machine-readable artifact. This threshold applies to all `t≥20`, in particular the official infinite tail, not merely to a range that was sampled.

## Prime-exponent obstruction

Write `q(t)=2^t+3`. If a Mersenne number `2^q−1` is prime, then `q` must be prime: for composite `q=uv` with `u,v>1`, the proper factor `2^u−1` divides it. Thus it is enough here to impose necessary conditions for `q(t)` to be prime. A certificate `(p,m,a)` asserts `p>1`, `a<m`, `2^m≡1 (mod p)` and `2^a+3≡0 (mod p)`. For all `t≡a (mod m)` it gives `p | q(t)`. Every retained `p<2^20`, and hence is a proper divisor for `t≥20`. Primality of `p` itself is not needed in the proof or verifier.

The extended corpus combines the original eighteen classes, effective classes found using primes through 2,000, and fifteen effective factor classes whose periods divide 1,441,440. The latter came from an exact scan of primes through one million, with largest retained factor 270,271. There are 202 raw class rows and 118 after discarding any row whose residue class is contained in an already retained one. The independent verifier checks every modular certificate and that each official baseline class is retained or covered by a stronger class. Dropping a redundant row cannot change the survivor set.

## Why the count is exact despite the large period

Take the least common multiple `D` of all retained periods. Write `D` as a product of its maximal prime powers. A uniform residue modulo `D` is a tuple of independent uniform residues for these pairwise coprime factors, by the Chinese remainder theorem. An excluded class is a conjunction of residue restrictions on its participating coordinates. A prefix assignment keeps that class alive only as long as all its tested restrictions match. As soon as the class has no remaining variables, a live class excludes the entire branch. Each coordinate groups equal state updates and counts how many residues give each update; the sum of those weights is its domain size. At a leaf with no remaining live classes, all remaining values are allowed. This gives an exact integer dynamic program, not a numerical approximation or density heuristic.

To reduce the search, a maximal prime power occurring in exactly one retained class can be eliminated privately. For class `j`, let `P_j` be the product of its private domains. Conditional on the shared coordinates, if its shared restrictions all match then exactly one private tuple triggers it, yielding `P_j−1` acceptable tuples. If a shared restriction fails then all `P_j` tuples are acceptable. The factors for different classes multiply. A class with no private coordinate has `P_j=1` and is a hard veto on a completed match. The weighted counter uses 29 private prime powers, 23 remaining shared factors, and 3,158 memoized states for the final certificate. The independent Python verifier uses ordinary set-based state and **does not** perform private-coordinate elimination; it obtains the same exact count.

| Verifiable stage | Retained classes | Exact survivor fraction, rounded |
| :-- | --: | --: |
| Original eighteen | 18 | 24.5212590864% |
| Exact period 1,441,440 grid with all old conditions | 33 | 23.5336687122% |
| Add prime factors up to 500 directly by CRT | 40 | 21.2663028361% |
| Add prime factors up to 2,000 directly by CRT | 111 | 18.0495667635% |
| Combined 2,000 + the extra grid classes | **118** | **17.9881197238%** |

The period for the last completed combined stage has 109 decimal digits. Only the exact fraction of periodic survivors is asserted; there is no probabilistic independence assumption about the integer forms or their primality. The upper density of indices giving joint primality is at most that fraction because their indicator is bounded by the periodic sieve indicator except in a finite prefix.

## Reproduce

```sh
node discover_wheel.js fermat-mersenne-wheel.json
node count_crt_bounded.js
node count_crt_weighted_bounded.js
python3 -I verify_crt_count.py crt-count-certificate.json baseline dense1441440 500 2000
python3 -I verify_crt_count.py crt-weighted-independent-input-2000.json weighted2000
```

The weighted output certificate and the weighted case input to the independent verifier agree byte-for-byte as the parsed JSON record. Original generator, raw EXIT0 receipts, independent replay, and the condensed certificate are archived. Larger trial cutoffs were resource-limited and are excluded from the claims. The fixed four small exceptional cases and the all-index implication remain open here. Credit to @kimihiro64 for the previously added nine official classes, and to the earlier Fermat–Mersenne reduction for the exponent lemma and original nine.
