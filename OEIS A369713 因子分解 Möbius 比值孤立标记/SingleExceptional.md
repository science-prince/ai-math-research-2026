# A369713: dominated covers for one exceptional factor

**Scope.** Exact paper theorem for an additional infinite class of fully colliding multiplicative partitions, plus its precise contribution to the absolute Möbius sum. This is not the unrestricted A369713 conjecture or a machine-checked Lean proof. Official registered statement f5d762b0f92197dfcb9c6e8278d83545c0d791d5; current merged R1 f38a08d84f48ea4433f0910fa11e610b83d31be8 handles the isolated-prime criterion, R2 d72cd114e50d2081955657e4d93dc8fd66e1b7fa reduces to general sign/recursion, R3 4e0a1821dcf602d82789364d002362afb7998e8a prime signatures. Open #326812 is an integer-partition bridge, not this formula. Mirzavaziri–Yaqubi, arXiv:2611.18194v1, Lemma 5/Theorem 6, proves the pointed case; their §4 and Conjecture 8 do not contain this upper-interval formula. A focused search also did not identify an earlier identical statement; this is a new proof within this research, not a claim to have exhaustively ruled out all prior literature.

## Exact general dominated-cover principle
For a finite poset with top 1, write U(x)={y:x≤y} and μ(x)=μ(x,1), so Σ_{U(x)} μ=0 if x≠1. Suppose x has exactly two distinct covers A and B, both proper (not top), and every strict coarsening of A lies above B. Then A is not above B (distinct covers cannot be comparable), and U(A)∩U(B)=U(A)\{A}. Every y>x lies above some cover by finiteness, so U(x)\{x}=U(A)∪U(B). Hence
    μ(x)=−Σ_{U(A)∪U(B)} μ
        = Σ_{U(A)∩U(B)} μ
        = Σ_{U(A)\{A}} μ
        = −μ(A).
This argument is on distinct poset elements and uses no multiplicity count for groupings.

## One exceptional numerical factor, repeated ordinary factor
Let integers a,w≥2, w≠a and r≥0. Write W_r(w,a)={w}⊔{a repeated r times}. Use the exact numerical-multiset coarsening order: a coarsening groups occurrences and multiplies each nonempty block, distinct resulting multisets counted once. Every proper coarsening arises by a chain of binary merges within its realizing blocks; every binary merge drops cardinality by one, so binary merges are exactly covers. The upper interval of any W in the factorization poset is precisely its coarsening poset.

**Theorem:** μ(W_r(w,a),{w a^r})=(-1)^r.

For r=0 W is top, μ=1. For r=1 it is a two-factor coatom, μ=−1. For r≥2 the only possible binary merge types are
    A={wa}⊔{a repeated r−1 times}
    B={w,a²}⊔{a repeated r−2 times}.
Both contain r≥2 factors and are proper. They are distinct: wa>a and wa>w, and equality of the two numerical multisets would require wa to occur in B, forcing wa=a² (since it cannot equal a or w), contradicting w≠a. This also treats w=a², where B contains two equal w factors; no assumption of distinct w and a² is used.

Every strict coarsening of A admits a first binary merge. If that merge is wa with one a, the result {wa²}⊔{a repeated r−2 times} is also reached from B by merging w and a² (two occurrences even when equal). If it is two a factors, then r≥3, and the result {wa,a²}⊔{a repeated r−3 times} is reached from B by merging w and one of its r−2 copies of a. This exhausts all binary merges, including r=2 (only first case) and r=3 (both, with the latter having zero remaining a). Thus every strict coarsening of A is above B, transitivity included.

Apply the dominated-cover principle to deduce μ(W_r) = −μ(A)=−μ(W_(r−1)(wa,a)). Since wa>a, the new exceptional factor is again unequal to a; induction on r yields (-1)^r for every w≠a. No ratio-isolation or algebraic independence is necessary.

For comparison, when w=a, all factors are equal, and for r≥2 there is precisely one cover, itself proper. Its upper ideal equals all strict coarsenings, so μ=0, as proved separately in EqualFactorsVanishing.md. When w=a and r=0,1, the values are 1,−1. This explains why w≠a is essential for r≥2.

## Exact contribution newly added beyond ratio isolation
Our prior RatioIsolatedMarker result uses S=W−{marker} and the disjointness of subset-product set R(S) and marker·R(S). For r≥2 every occurrence of a fails the ratio-isolation test because another copy a is available. The unique exceptional occurrence w is not ratio-isolated iff w=a^ℓ for some integer 1≤ℓ≤r: all signed differences of exponents of subset products of a^r range exactly from −r to r, and w>1 forces ℓ>0. Here w≠a excludes ℓ=1, so the new fully colliding class is exactly
    W={a^ℓ}⊔{a repeated r times},   2≤ℓ≤r.
For r=0 or 1 there is no such new class; if r=1 and w≠a, each is ratio-isolated. For this class n=a^(r+ℓ), every value has absolute μ=1.

Consequently at any fixed n>1 the additional absolute Möbius contribution beyond the ratio-isolated class is exactly
    C(n)=Σ_{a≥2, s≥4: a^s=n} (floor(s/2)−1).
Indeed for any a,s in this sum, ℓ ranges over 2,...,floor(s/2), r=s−ℓ, giving valid distinct new W. Conversely each new W has this representation. The repeated numerical factor a is uniquely identified because r≥2 and the exceptional a^ℓ is unequal to a and has multiplicity one. Having recovered a from W, r is its multiplicity, and a^ℓ is the remaining factor; ℓ is unique because powers of a>1 are strictly increasing. Therefore no number with multiple perfect-power representations causes double counting.

For the union of this class with all ratio-isolated factorizations, choose a canonical ratio-isolated marker whenever available, otherwise the unique exceptional factor w from the new class. Each W has |μ(W)| equal to the number of distinct orderings of its unmarked factors: the earlier formula for ratio isolation, exactly one ordering (all a) for a new W. Prepend the canonical marker to each such ordering. This is injective into ordered factorizations of n: the complete list recovers W as numerical multiset and tail ordering exactly. Thus the combined contribution is at most H(n)≤n² as before, without adding upper bounds twice or disturbing the exact recurrence. The remaining fully colliding classes are not controlled.

## Actual verification
Python pair-merge transitive closure and independent JavaScript occurrence-to-block enumeration (deduplicating numerical products) each evaluated all 2066 input triples from the union of a=2..10, w=2..20, r=0..8 and a∈{2,3,4,6}, w=a^e, e=2..12, r=0..12. They both independently evaluate μ by exact recursive sum over whole distinct upper intervals, check the two-cover/upper-ideal identity for r≥2,w≠a, the fully colliding subset-product test, and the all-equal boundary. Both have 264 new fully colliding cases and identical SHA256 digest of sorted case rows. Independent finite enumeration by repeated factor and by perfect-power representations gives 37 distinct n and 99 new factorization classes n≤100000; largest count is 11 at n=65536. Finite diagnostics support but do not prove the unrestricted formula, which remains open.
