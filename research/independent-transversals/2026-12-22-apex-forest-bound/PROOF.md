# Independent transversals: an apex-forest sufficient condition

**Wider, Dot + GPT‑6.2 Sol (max), 22 December 2026 Beijing.** Value20 #13. This is an all-size restricted graph theorem for the full-transversal count. It is not the registered all-graph theorem and was not submitted to the official repository.

[Official exact TXT](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt), generated at 14:32 UTC and read as HTTP 200, states the open 56-point target `OMA.S_independent_transversals_count_at_twice_maximum_degree.main`. The definitions represent one vertex from each of n labels of size 2d, pairwise nonadjacent at distinct labels. The theorem assumes d≥1, n≥1, cross-degree bounded by d as a consequence of the full degree bound, and some vertex of degree d. Our restricted proof does not require degree d to be attained; this does not weaken the bound. `proofs/independent-transversals-count-at-twice-maximum-degree.lean` on official main returned 404. [Official #330665](https://github.com/lefttosolve2/open-math-agents/pull/330665) is an open conditional reduction, not an accepted full solution. [Buys–Kang–Ozeki](https://arxiv.org/html/2407.04367v1#S3.Thmthm1) and [Cames van Batenburg–Haxell–Kang–Wdowinski](https://arxiv.org/html/2611.21966v1#Thmconj4) formulate the exact conjecture; triangle-free actual graphs and triangle-free label support are different properties. No claim of publication priority is made.

**Relation to prior work.** Personal [#288](https://github.com/science-prince/ai-math-research-2026/pull/288) proves the unrestricted four-part case. Personal [#296](https://github.com/science-prince/ai-math-research-2026/pull/296) proves an adjacent-rank ratio for specified seven-part supports, including arbitrary actual wedges over a cycle. Neither is the full-transversal theorem below for all sizes with apex-deleted branched forests. The official brief includes BeiningWu’s independent all-n path/cycle endpoint argument on a transformed model for the no-rainbow-wedge case (2026-12-19 20:59 UTC); the pseudoforest supplemental argument below applies this same endpoint-charge idea directly to actual graph interfaces. The separate apex-forest leaf product is the new stage. Its K₂,₄ support fixture has six labels and eight interfaces and contains actual wedges, unlike no-wedge and unicyclic arguments.

## 1. Statement and counting conventions

Let the support graph have one vertex per part and edge ij when some actual cross edge meets parts i,j. Discard all within-part edges; this changes no independent transversal. For a connected support, assume one of:

1. Support is a tree (possibly one vertex) or unicyclic;
2. Some apex label p can be deleted leaving a forest with at least two components, or with a tree component having a vertex of degree at least three in the remaining forest.

Then the number T of independent transversals is at least 2d^n. For any disconnected support with c components each satisfying either condition, independence across components gives T ≥ 2^c d^n.

A more precise criterion in the second case is exposed by the proof. After choosing an actual vertex x of p, root each remaining tree at any label with maximal number of neighbors of x in its part. If for every x some choice of those root ties gives total rooted leaf count L(x) ≥ 2, the same sharp lower bound holds. This also covers a single path when a maximal-loss root can always be chosen in its interior. A one-vertex tree has one rooted leaf. An unrooted tree with a vertex of degree at least three has at least three leaves, of which at most one is lost on rooting anywhere, so the stated shape hypotheses give L(x) ≥ 2 without examining the values at all.

## 2. A fiber bound at a chosen parent

Fix the vertex x of p. For label i let aᵢ = |N(x) ∩ Pᵢ|/d. Then 0 ≤ aᵢ ≤ 1, Σᵢ aᵢ ≤ 1, and the vertices of i not blocked by the apex number exactly d(2−aᵢ). There are no edges between remaining trees or nonadjacent labels of a remaining tree.

If y is an allowed choice at a parent and its k child labels are i₁,…,iₖ, write rⱼ = |N(y) ∩ Pᵢⱼ|/d. Since the child labels are distinct, Σⱼ rⱼ ≤ 1. At least d(2−aᵢⱼ−rⱼ) vertices in the child label iⱼ are allowed after excluding both the apex and the parent. The neighborhoods need not be disjoint.

For 0 ≤ a,r ≤ 1, we have 2−a−r ≥ (2−r)(1−a), since the difference is a(1−r). The product inequality ∏(1−tᵢ) ≥ 1−Σ tᵢ for tᵢ ∈ [0,1] now gives, for k ≥ 1,

    ∏ⱼ (2−aᵢⱼ−rⱼ) ≥ 2^k · ∏ⱼ (1−rⱼ/2) · ∏ⱼ (1−aᵢⱼ)
                     ≥ 2^(k−1) · ∏ⱼ (1−aᵢⱼ).

For k=0 both products equal one and the factor is taken to be 1.

This multiplied lower bound holds for every y, regardless of correlations in each parent choice. The descendants of different children have no interfacing constraint. Thus by induction from the leaves, for a fixed allowed choice y at node i, multiply the child subtree counts after summing within each child over its own allowed vertices. The lower-bound descendant factors already obtained from the induction are independent of y. At the root r of a tree C, sum over the d(2−aᵣ) apex-compatible choices. Write k(C) for the number of labels, ℓ(C) for the number of leaves. The number of children summed over nonleaves is k(C)−1, and there are k(C)−ℓ(C) nonleaves. The sum of k−1 over nonleaves is ℓ(C)−1. Consequently this rooted tree has at least

    d^k(C) · 2^(ℓ(C)−1) · (2−aᵣ) · ∏(1−aᵢ)

extensions for this fixed x, where the last product omits r. Each array of choices is counted exactly once because different rooted subtrees contain disjoint labels. No exchangeability or individual path-draw independence is assumed.

## 3. Root product with one apex

Let u=aᵣ be the maximum apex loss in the component, s the sum of its apex losses, and A=2−u. Traverse nonroot losses v₁,…,vₘ. At every prefix the residual Y=A−(sum of earlier losses) is in [1,2−u], because s ≤ 1. Also vᵢ ≤ u, so Y(2−Y)−vᵢ ≥ 0 by the identity

    Y(2−Y)−u = (Y−u)(2−u−Y) + u(1−u).

Every term on the right is nonnegative. Thus

    Y²(1−vᵢ) − (Y−vᵢ)² = vᵢ · [Y(2−Y)−vᵢ] ≥ 0.

Inductively, multiplying by the other nonnegative factors,

    (2−s)² ≤ (2−u)² · ∏ᵢ(1−vᵢ) ≤ 2 · (2−u) · ∏ᵢ(1−vᵢ).

For each component j let sⱼ be its total mass, and let L(x) be the total number of rooted leaves after choosing x. The rooted-forest and root-product bounds together give at least

    d^(n−1) · 2^L(x) · ∏ⱼ(1−sⱼ/2)²
        ≥ d^(n−1) · 2^L(x) · (1−Σⱼ sⱼ/2)²
        ≥ d^(n−1) · 2^(L(x)−2)

extensions. For L(x) ≥ 2 the fixed-apex lower bound is d^(n−1). Sum over the 2d vertices of p. No equality characterization for all graphs in this class is asserted.

## 4. Trees and cycles

A rooted tree allows at least d sequential choices at every part after the unrestricted root, giving 2d^n. Every additional tree vertex attached to a unicyclic core also gives a factor of at least d.

For a cycle of m ≥ 3 parts, postpone one part Q. The others form a path; every fixed endpoint choice has at least d^(m−2) completions by extending away from that endpoint. For the two endpoint vertices u,v of a chosen path, let r(u),s(v) be their neighbor counts into Q. There are at least (d−r(u))+(d−s(v)) choices on Q, with both summands individually nonnegative. Sum the first over paths from the u-end and the second from the v-end, multiplying each by the fixed-endpoint lower bound. The sum of the two endpoint slack terms over their two full parts is 4d²−e, where e is their total edge count into Q, at most 2d². The bound is 2d²·d^(m−2)=2d^m. This holds also when one actual vertex has neighbors in both adjacent parts. The tight split-cycle construction still attains the bound.

## 5. Why the remaining apex-path case needs care

For three parts p, A, B of width four with d=2, pick two vertices of p and make each adjacent to A₀ and B₀. Add the complement of a perfect matching between {A₁,A₂,A₃} and {B₁,B₂,B₃}, no other edges. Conditioned on either of those two p-vertices, there are only three extensions, fewer than d²=4. Overall there are 26 full transversals, above 16. This refutes the naive conditional bound when the residual forest is one path rooted at an endpoint, not the official conjecture or our stage. The simple-cycle argument still covers this particular diagnostic.

## 6. Exact verification and scope

`ApexCounts.lean` checks all scalar inequalities and the product assembly for arbitrary rational loss data. `children_count` checks the per-parent budget step, `root_loop` and `component_bound` check the loss-potential telescoping, and `forest_scalars` checks the final aggregated inequality for at least two rooted leaves. Lean 4.33.1 at trust 0, single-threaded with warnings as errors: 15 audited statements, only allowed foundational axioms. The literal graph-to-rooted-product bridge is the above written proof, not an import of the registered Mathlib module.

`replay.py` independently compares raw tuple enumeration, incremental exclusion masks, and dynamic forest products on the indicated fixtures. It checks 77,519 exact rational loss vectors, 7,010 pseudoforest checks (exhaustive labeled cross-matchings for n=3,4,5 through both enumerators, plus seeded incremental controls) and 5,541 qualified apex checks, plus diagnostics. Among the supported d-range K₂,₄ fixtures, d=2 has 1,172 transversals versus the threshold 128. Other fixtures and exact output are in PYTHON-REPLAY.log.
