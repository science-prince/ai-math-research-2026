# A369713.R2.H1: exact counterexamples to the all-factorizations sign reduction

**Status.** Genuine finite mathematical disproof of the registered R2.H1 sign-alternation hypothesis, subject to the explicit exact-poset certificate below. NOT a disproof of the original global polynomial-bound conjecture A369713. NOT a counterexample to Mirzavaziri–Yaqubi Conjecture 8, which only asserts sign at the prime-factorization bottom. NOT an accepted Lean/stock official disproof yet. No new official PR submitted.

## Exact official target and current preflight
Official repository lefttosolve2/open-math-agents main file `reductions/oeis-a369713.R2.lean`, git blob d72cd114e50d2081955657e4d93dc8fd66e1b7fa, namespace `OMA.R_oeis_a369713_R2` (reduction credit @survexman), defines:
```lean
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu →
  ∀ x ∈ factorizations n, 0 ≤ (-1) ^ (x.card + 1) * mu x
```
The exact registered original statement is `statements/oeis-a369713.lean`, blob f5d762b0f92197dfcb9c6e8278d83545c0d791d5, with FollowsMoebius giving value 1 at top and minus the sum over all distinct proper coarsenings on all other factorization multisets. Merged R1 blob f38a08d84f48ea4433f0910fa11e610b83d31be8 independently proves existence and uniqueness on factorizations of this recurrence by strict cardinality drop. Thus supplying the true negative sign at one actual factorization and one (indeed every) such μ refutes H1. The current GitHub exact-title all PR search for oeis-a369713.R2.H1 returned zero, and both proofs/oeis-a369713.R2.H1.lean and reductions/oeis-a369713.R2.H1.lean returned 404. The public Left to Solve problem page search snapshot displays R2.H1 as open; exact fresh registration check separately requested from root. No claim that the parent original problem is refuted: R2.main only gives an implication from both H1 and H2.

## Proof of exact finite model
Take n=2^N. Every factor a≥2 in a numerical factorization of n is a positive power 2^j, since a divides a prime power; conversely each multiset of positive integer exponents with sum N gives exactly one numerical factorization. Multiplication corresponds to adding exponent values. Since exponentiation 2^j is injective, different exponent multisets are different numerical factorization elements; assigning occurrences to blocks then summing exponents is exactly the registered Refines relation in both directions. Each operation of merging two occurrences decreases the cardinality by one. Every strict coarsening can be constructed by such merges (for each realizing grouping, successively combine its elements inside each block). Therefore the set of children of a partition X obtained by pair merges, with numerical duplicates removed, is exactly its set of covers; every proper upper element appears by paths of these covers. No labeled-grouping multiplicities are included.

Thus for any chosen W, let P=U(W) list of distinct coarsenings sorted by increasing part count, with ties lexicographic. Top (N) comes first; W comes last. For row i with tuple X_i:
    C_i = {j: X_j obtained by a single distinct pair merge of X_i};
    U_i = (⋃_{j∈C_i} ({j} ∪ U_j)).
Every j in these sets is earlier than i; U_i is exactly the strict upper interval, by path decomposition. Define m_i=1 for singleton top, and m_i=−Σ_{j∈U_i} m_j otherwise. Induction over i proves m_i equals the actual upper Möbius value in the full factorization poset, because every coarsening of X_i lies within P and duplicates in the upper sets are removed. This is also true for any μ satisfying FollowsMoebius, by uniqueness of the recurrence, irrespective of its values outside P or outside factorizations.

Two independently written executable exact integer engines verify this full finite calculation: Python generates all numerical coarsenings by recursive pair merging; JavaScript directly enumerates assigning each exponent occurrence to any existing/new block, deduplicating equal numerical partial partitions after each step. In either algorithm the construction of all valid groupings is complete as argued above; in the JS algorithm, colliding partial numerical states have identical future extension choices, so deduplication never loses a possible final partition. They compute m_i by integer sums, not floating point. Both independently build rows [tuple, m_i, sorted C_i, sorted strict U_i] and their canonical compact JSON digest is identical. Each row is a directly checkable finite certificate of exact covers, reachability closure, and Möbius sum. `SignCounterexample.py --data` emits the full raw JSON following its summaries; `node SignCounterexample.js --data` independently emits the same rows (when run as a file). The compact N24 row slices encode U_i using hexadecimal bitset Σ_{j∈U_i} 2^j with row indices zero-based, and can be converted back to the raw rows. These are exact numerical certificates, not a formal Lean compilation.

## Three actual counterexamples

* N=22: W=(1^6,2^2,3^4) in exponent notation, i.e. six 2's, two 4's, four 8's in the numerical factorization of 2^22=4194304. Exactly 12 factors. Upper interval inclusive 691 distinct partitions. Signed μ-sums by cardinality k=1..12:
  [1, -11, 70, -330, 1202, -3444, 7764, -13150, 14996, -9683, 2437, 148].
  The proper sum is −148 and μ(W)=148; (-1)^(12+1)*148=−148<0.
  Exact raw row SHA256 1529365d2ac99c04ad2dc75b844a5839e64a782da139c479ec4e266621978edf.
* N=23: W=(1^7,2^8), seven 2's, eight 4's. Exactly 15 factors, upper interval 1006. Signed μ-sums by part count:
  [1,-11,77,-385,1471,-4435,10692,-20575,30296,-30373,15165,3177,-7966,2898,-32].
  Proper sum 32, μ(W)=−32; (-1)^(15+1)*(−32)=−32<0.
  Exact raw row SHA256 c876cc0b15553da2bad2e27322476a2c17b7f4ca9b25ca0bffdc969582c9b9f2.
* N=24: W=(1^6,3^6), six 2's, six 8's. Exactly 12 factors, upper interval 643. Signed μ-sums by part count:
  [1,-12,84,-440,1652,-4158,6875,-7394,5027,-1990,353,2].
  Proper sum −2, μ(W)=2; (-1)^(12+1)*2=−2<0.
  Exact raw row SHA256 4ef27c3b5ad7738fd277ddcffabb1243271449b2d1d615faff636ab619a80dcb.
  This is an especially simple formal-certificate candidate: X is above W iff Σ floor(x/3)≥6 (capacity for six size-three occurrences). Necessity: each special occurrence fits inside some output block, so a block x hosts ≤floor(x/3) specials. Sufficiency: choose counts 0≤b_x≤floor(x/3) summing to 6, which is possible by filling successive capacities; each output block then has remaining exponent x−3b_x≥0 and their residuals sum exactly 6, so distribute the six size-one occurrences to fill them. Numerical duplicate outputs are counted once. Both numeric algorithms checked their entire computed upper set equals this capacity test over all partitions of 24. (Analogous capacity Σ floor(x/2)≥8 holds for N23.)

The explicit lists of cardinality sums check the bottom recurrence arithmetic; the full finite certificate is independently reproducible with exact cover and upper sets. For the compact N24 certificate, each row is [partition exponent list, μ, immediate child indices, strict-upper hex bitset], split into five note slices of row indices [0,149],[150,299],[300,449],[450,599],[600,642]. The index order is by cardinality then lexicographic, raw digest above. A separate root independent occurrence grouping/BigInt computation confirmed N22 full scan and both N23 and N24 selected examples, including exact upper counts and capacity test.

## Scope and additional finite observations
The N22 whole integer-partition scan found 10 sign violations among 1002 partitions; N23 has 47 among 1255. Pair-merge exact scans N=2..21 found zero violations (not a proof of minimal n among all integers; only this finite pure-power slice). The original A369713 is about sum of absolute values, which is not directly contradicted by a negative sign-normalized μ. The prime factorization of 2^N is (1 repeated N), distinct from all counterexamples here; its value is zero for N≥3 by the equal-factor lemma, consistent with the narrower paper Conjecture 8. Proper attribution to official R2 reduction and the cited paper retained. The other R2.H2 signed recursion is not disproved here. A stock accepted OMA.disproof for the exact registered H1 would still require the formal kernel proof; this paper/code packet makes only the finite mathematical counterexample claim.
