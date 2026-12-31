# Visible roots and label distances from the singleton-free tree inventory

Two alternative all-diameter subfamilies, independent of the three-edge anchor rank condition. Research-stage proofs and small exact audits, not a full official residual leaf. As before, a proper tree's ordinary chromatic symmetric function determines properness, the core weight multiset, and its entire weighted forest polynomial by setting the singleton variable to zero. All core weights are positive (in fact at least two), and the original tree is recovered by attaching w−1 leaves to each weighted core site.

## 1. Marking a visible root before using the known rooted method

Let r be a core site of weight b, and let B be the set of masses of **all subsets of the other core sites**, including the empty subset. Suppose \(B\cap(b+B)=\varnothing\). In particular b is a unique weight (otherwise both 0 and b belong to B). Examples are \(b>\sum_{v\ne r} w(v)\), or an integer d≥2 dividing all weights other than b and not dividing b.

In every monomial of the core weighted forest polynomial, the block containing r has mass in \(b+B\); every other block has mass in B. Because the families are disjoint, the monomial has exactly one factor indexed by \(b+B\), including multiplicities. Replace that factor of index h by \(z^h\), leaving the other factors alone. Do this **linearly**, with all coefficients unchanged. This gives the weighted rooted forest polynomial \(P_{S,r}(z,\mathbf p)\), not merely some unrooted fragment counts. Every rival with the same multiset of weights has the same unique b and same separating sets, so the identical process marks its corresponding root.

The rooted-U reconstruction is established for ordinary rooted trees by [Aliste-Prieto–de Mier–Zamora](https://www.sciencedirect.com/science/article/pii/S0012365X20304416), and the positive weighted version below is already used in the [bare-root reconstruction](https://itsdavis.com/solved-conjectures/docs/research-results/stanley-tree-subdivisions/bare-root/). Here the point is this arbitrary **subset-mass visibility** condition and the single unmarked-layer extraction for a proper tree; we do not claim the rooted factorization or the previously known special bare-root modulo theorem as new. In the latter every other weight is divisible by d, the exceptional weight is 1, and an extra ordinary layer handles its possible original singleton; that issue does not arise for a proper tree.

For completeness let child branches indexed by i have rooted polynomials P_i and unrooted polynomials U_i. The child edge retained or deleted gives directly
\[
 P_{S,r}=z^b\prod_i(P_i+U_i).
\]
If branch i has mass \(h_i\), its factor is monic linear in \(p_{h_i}\): the sole ordinary connected contribution is \(p_{h_i}\) with coefficient one, and every other ordinary component and every nonroot component in P_i has smaller mass, by positivity. The factor is irreducible (quotienting by that monic linear relation leaves a polynomial ring). None is divisible by z, since specialization at z=0 gives its nonzero U_i. Unique factorization recovers b as the z-valuation, and recovers the branch factors with normalization given by the coefficient of \(p_{h_i}\). Subtract each factor's z=0 part to leave P_i, and recurse at lower mass. This proves reconstruction of the weighted rooted core; forgetting the root and replacing each weight by its original leaf star finishes. It imposes no color multiplicity, diameter, star, or incidence-rank premise on the core.

Exact examples in the log are 37-vertex and 71-vertex proper trees on the same nine-site branched core, with multi-repeat weights \((2,2,2,4,4,4,6,6,7)\) and \((3,3,3,4,4,4,5,5,40)\). The root is at the unique exceptional site: 7 is rare modulo 2 and 40 exceeds the remaining total 31, respectively. The audit enumerates the complete core forests, marks roots from the unrooted polynomial, compares actual rooted block membership, and separately checks the product recurrence.

## 2. A cancellation-free labelled metric criterion

A **label** is a weight present at exactly one core vertex. Call a core weight/forest regime *cancellation-free* if the mass of every connected block with at least two sites differs from every individual weight. Two sufficient conditions used here are:

* A condition on the invariant weight multiset alone: no submultiset of size at least two has the mass of any singleton. In particular all weights in an interval \([M,2M-1]\) suffice.
* Exactly one weight a has repetitions, with r occurrences, and the uniquely labelled sites are independent. There exists d≥2 dividing every unique weight such that the additive order of a mod d is **strictly greater than r**, equivalently \(d/\gcd(d,a)>r\). A nontrivial connected block includes at least one repeated site (unique sites are independent). If it includes t of the repeated sites then \(1\le t\le r\), and its sum is congruent to \(ta\ne0\pmod d\). It is not a unique weight, and exceeds a because it contains at least two positive weights and one is a. This proves the assertion for all such blocks, not just for pairs or proper subsets of the repeated sites. The edge-type invariant detects independence of the unique sites, so a rival inherits this sufficient condition. The multiset-alone condition likewise automatically transfers.

Assume either transferable certificate holds, and the original core has at least two labelled sites with **every core leaf labelled**. Then its unweighted core and its embedding of these labels are determined. Furthermore its weighted core, and hence original tree, is determined if either there is only one repeated weight in the whole core, or the set of weights at **unlabelled degree-two core sites has size at most one**, allowing any number of other repeated weights on the branching sites.

### No cancellation means whole connected labels are readable

Divide the full weighted forest polynomial by \(P=\prod_v p_{w(v)}\). For every forest term the normalized numerator lists the masses of non-singleton components and its denominator lists the weights of vertices inside those components (singletons cancel in the normalization). By the regime above **no factor of this numerator can occur in this denominator**, hence there is no further cancellation. In particular a reduced monomial with exactly one numerator factor, counting multiplicity, cannot have arisen from two or more non-singleton components. Its denominator gives the exact multiset of weights of the sole non-singleton component. Conversely every nonsingleton connected subset occurs once as such a component, since its induced tree must retain all internal edges and every other edge is omitted. This recovers counts of connected subsets by their entire weight multisets. No assumption that different subsets with identical weights are distinguished is needed.

For distinct labels b,c find a connected multiset containing them with smallest possible cardinality. It is the weight multiset of their unique simple path: any connected vertex subset containing both must contain that path, and at equality the subset is exactly the path. Thus both the distance \(d(b,c)\) (cardinality minus one) and the full path mass \(m(b,c)\) are readable. For identical endpoints use distance 0 and mass equal to their label.

### Distance vectors recover the whole core, including overlapping labelled paths

For any distinct labels b,c, and each integer \(0\le t\le d(b,c)\), form the distance vector to all labels of the site t from b along the b–c path. Its coordinate at label v is
\[
  \frac{d(b,v)+d(c,v)-d(b,c)}2
     +\left|\,t-\frac{d(b,v)+d(b,c)-d(c,v)}2\,\right|.
\]
This is the distance from v to its path projection plus the distance along the path. The projection is the common branch point of the three connecting paths; the two quantities follow by adding and subtracting their three distances. The formula is valid for interior labels, for v on the b–c path, and for v equal to an endpoint. The paths between all pairs of labels generate their minimal spanning subtree.

In that subtree every leaf is a label; if otherwise the leaf could be pruned. Consequently the difference between the distance vectors of sites x,y has sup norm \(d(x,y)\) within the subtree. The ≤ bound is the triangle inequality. For equality choose a labelled leaf on the x side of the first edge of the x–y path: the component after deletion contains an original subtree leaf (follow a branch away from the cut until it stops, or x itself if the component is a singleton), and its path from y passes through x. This proves injectivity of the vectors and shows that identical vectors from overlapping b–c paths are exactly the same site. Deduplicate them and join vectors at sup-norm distance one. A zero label coordinate identifies that labelled vertex, even if it is not a leaf. Since every original core leaf is labelled, this recovers the whole original core. For a rival one need not assume the leaf property in advance: the same vectors reconstruct its labelled spanning subtree, and that subtree already has the full detected number of core vertices (as in the original). Thus it is also the whole rival core and all its leaves are labelled.

If there is just one repeated weight, the unlabelled vertices all have that weight and the reconstruction is already complete.

### When branching sites have several repeated weights

First observe that the degree multiset at each weight is also known in the cancellation-free regime. In a normalized Laurent monomial its denominator exponent in a weight w is the number of w-sites in non-singleton components. Subtract this from the total multiplicity of w to count w-sites that are singleton core components. Sum that count over the terms from retaining j core edges, with their coefficients. The layer j is equivalently the total denominator factor count minus the numerator factor count, or k minus the number of blocks. For \(j=0,\dots,k-1\) this produces
\[
 S_{w,j}=\sum_{v:w(v)=w}\binom{k-1-\deg_S(v)}{j}.
\]
For a given v, these are precisely the choices of j edges excluding all its incident edges. The counts of sites with \(r=k-1-\deg_S(v)\) for \(0\le r\le k-1\) are determined uniquely by descending triangular inversion, since \(\binom rj=0\) for r<j and \(\binom jj=1\). Hence whether the unlabelled degree-two sites all have the same weight a_0 is an inherited invariant, and a_0 is identified whenever such sites exist.

Assign to each unweighted edge xy the mathematical length \((w(x)+w(y))/2\). The distance between labelled b,c in these lengths is \(m(b,c)-(b+c)/2\). Suppress exactly the **unlabelled** degree-two sites of the reconstructed unweighted tree, keeping all labelled sites including labelled degree-two sites. The unlabelled sites left after suppression all have degree ≥3 because the leaves were labelled. For an edge xy of the compressed tree, choose two anchors \(b_1,b_2\) in distinct outward branches at x away from y if x is unlabelled, or use x as both if x is labelled; choose \(c_1,c_2\) similarly at y. The branches exist by degree and contain labels by the spanning property. If \(\widetilde d\) is the measured labelled path length, then the repeated path decomposition gives
\[
 2\ell_{xy}
 =\widetilde d(b_1,c_1)+\widetilde d(b_2,c_2)
  -\widetilde d(b_1,b_2)-\widetilde d(c_1,c_2),
\]
where \(\ell_{xy}\) is the total length of this compressed route. Each endpoint's outward lengths occur once on each side and cancel, leaving precisely twice the traversed compressed edge. This remains true when a labelled endpoint is used twice. If the suppressed route had t unlabelled sites, all of weight a_0, then
\[
 2\ell_{xy}=w(x)+w(y)+2t a_0.
\]
The number t is known from the reconstructed unweighted tree; if t=0 no a_0 is used. The resulting sums \(w(x)+w(y)\), together with any one labelled weight, propagate uniquely across the compressed tree. Restore all suppressed sites with weight a_0. This reconstructs the weighted core, including all unlabelled branching weights, however often they repeat.

If unlabelled degree-two sites can have several different weights, the collapsed measurement alone mainly records their **sum**, not the order or its split per edge; this proof does not resolve that situation. Nor does it assert cancellation-freeness without one of the checked hypotheses.

## Exact witnesses and scope

One modular example is a repeated-weight-2 core with three two-edge arms on seven repeated sites, each capped by its distinct leaf of weight 9, 18, or 27. The order of 2 modulo 9 is 9>7; three labels suffice, despite seven repeated sites and the a-induced tree not being a star. The original proper tree has 68 vertices and diameter 8. In these and following examples every original tree is formed by attaching w−1 leaves to its weighted core.

For a multi-repeat band example use internal core path 0–1–2–3 with weights 10,11,10,11, and six uniquely weighted core leaves of weights 12 through 17 (two attached to each path end, one to each internal site). This is a 129-vertex proper tree of diameter 7. Inserting two extra sites of weight 10 on edge 12 gives a 149-vertex proper tree of diameter 9. All weights remain in [10,19], the only unlabelled degree-two weight is 10, and the compressed 1–2 route has length 61/2: endpoint weights 11,10 plus the two internal 10 contributions. The exact logs enumerate the weighted forest inventory, recover the connected block types, construct and deduplicate all distance vectors, and reconstruct every weight. A separate literal V8 check recomputes the compressed four-point lengths and the two suppressed sites. These examples illustrate a route distinct from the anchored three-edge incidence rank theorem.

These are restricted subfamilies of the unresolved inventory-to-isomorphism leaves, not a general result or a second official proof. No marker restoration or full metric theorem is claimed as Lean formalized.
