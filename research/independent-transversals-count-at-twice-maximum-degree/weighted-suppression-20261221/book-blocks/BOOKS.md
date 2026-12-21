# A noncactus extension of the 2d independent-transversal count

This checkpoint studies [the exact independent-transversal counting problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree), Value List 2 #3. It is a **strictly partial** result and not a proof, refutation, or submitted reduction of the full problem. The contribution below follows the earlier all-cactus and weighted degree-two suppression stages. It does not address arbitrary dense cores.

## Setup and theorem

There are n parts of size 2d, d≥1, with symmetric interpart conflict weights w∈[0,1]. Every vertex has weighted degree at most d. Within-part edges never affect a transversal and may be discarded. Divide the counting measure in each part by d, so every part has mass 2 and every choice has conflict degree at most 1. Compatibility is 1−w; the normalized count is the integral of the product of all compatibilities. Normalization divides the ordinary count by d^n.

A **book block** means the interaction graph K_{2,t} with two pole parts P,Q and t page parts U_i, together with an optional P,Q arm. Zero weights on template arms are allowed. The two main conclusions are:

1. An isolated book with t≥2 has normalized count at least 2^{t−2}(2+2M), where M is the total normalized conflict mass on the optional P,Q arm (zero if absent). In particular the sharp 2d^n bound holds. This extends, via the prior two/three-internal-part suppression lemma, to a bare theta graph (indeed arbitrarily many internally vertex-disjoint paths connecting two poles, meeting only at the poles).
2. For a tree of blocks consisting of bridges, cycles and book blocks with t≥6, the normalized count is at least 2 per nonempty connected component. A connected graph with at least two blocks has normalized count at least 9/4. Here a tree of blocks is formed by gluing blocks at single parts, so the bipartite part/block incidence graph within a component is a tree. The standard block-cut tree of a connected graph has this property (degree-one part nodes can be included). This allows arbitrarily many noncactus blocks and arbitrary attachment sites. The same mixed bound covers sparsely attached t=3,4,5 blocks and diamonds attached only at poles, with the precise restrictions below.

The graph-level proof uses finite sums with arbitrary real weights. All local conditions are on actual part choices, not the quotient degree.

## Integral bounds for a single book

Fix pole choices x,y. Write f(x,y) for the optional chord conflict, a_i(x) and b_i(y) for their respective degrees into U_i, and A=Σa_i, B=Σb_i. A,B≤1. The exact U_i factor is
$$
 C_i(x,y)=\int_{U_i}(1-w(x,u))(1-w(y,u))\ge2-a_i(x)-b_i(y).
$$
Each C_i is nonnegative, and page factors multiply because the pages have no mutual constraints.

### Product bound

For nonnegative vectors a,b of length t≥2 with sums A,B≤1,
$$
 \prod_i(2-a_i-b_i)\ge 2^{t-2}\big[(2-A)(2-B)-\sum_i a_i b_i\big].\tag{1}
$$
To see this, fix b, set u_i=2−b_i≥1, and use the elementary product bound
(\prod_i(1-z_i)\ge1-\sum_i z_i) for 0≤z_i≤1. It follows by multiplication and induction. With z_i=a_i/u_i the lower bound for the product is exactly the weighted average of its values at a=0 and a=e_i with probabilities 1−A and a_i (e_i denotes the i-th unit vector). Apply the same bound to b separately for each of those a values (2−a_i≥1). For two independent draws, after division by 2^{t−2}, the product is 4 if both vectors are zero, 2 if exactly one is zero, 1 if both are different unit vectors, and 0 if they agree. Its expectation is (2−A)(2−B)−Σa_ib_i, proving (1).

### Chord compensation (also used below for a fixed page)

The formulas work for pole measures possibly trimmed by choices, with total masses p,q∈[1,2], p+q≥3. Let a_0(x),b_0(y) be the degrees of f computed using these pole measures, both at most 1. Then A+a_0≤1 and B+b_0≤1 imply
$$
 \int_{P,Q}(1-f)(2-A)(2-B)\ge pq+(p+q-3)M\ge pq,\tag{2}
$$
where (M=\int_{P,Q}f) in the current measures. In fact, the product is at least 1+a_0+b_0 pointwise. Its integral without 1−f is pq+(p+q)M; the removed f-weighted integral is at most 3M.

For the isolated book the measures are the original pole measures, p=q=2. For (α_i=\int_P a_i, β_i=\int_Q b_i) one has α_i+β_i≤2 by integrating the total degree cap on page U_i. Hence α_iβ_i≤(α_i+β_i)/2 by AM-GM and α_i+β_i≤2. Since the poles spend at most 1 per choice including the chord, Σ(α_i+β_i)≤4−2M. The chord-weighted collision term in (1) is at most Σα_iβ_i≤2−M. By (1) and (2) the normalized count is at least 2^{t−2}(4+M−(2−M)), as claimed.

For a generalized theta template, discard interpart zeros or keep them as zero arms. Between the two poles, every path with at least two internal parts can be suppressed, using the previous paper-certified local replacement for two and three internal parts; all longer runs decompose into lengths 2 and 3. That replacement retains any already-present pole chord by multiplying compatibilities and does not increase either endpoint degree, and gives a pointwise comparison conditioned on both poles. Removing those paths therefore does not hurt the lower bound on normalized count. The remaining paths with one internal part are exactly the book pages, possibly with the resulting chord. One or zero page yields just a triangle, a path or an edge/isolates; these are already covered by the prior cactus theorem. This is a bare-theta statement, not a suppression theorem for paths whose internal choices carry attached blocks.

## Rooted book bound at a pole

Fix x in P. Let a_i=a_i(x), a_0=∫_Q f(x,y), and s=a_0+Σa_i≤1. Denote by r and q the two largest a_i, in that order (t≥2), and label the corresponding pages 1,2. Set
$$
 \chi(y)=1-f(x,y),\quad R=\int_Q\chi=2-a_0,\quad
 \gamma_i(y)=\int_{U_i}(1-w(x,u))w(y,u).
$$
Then (C_i=(2-a_i)-\gamma_i). Each 0≤γ_i≤b_i(y), so (\sum\gamma_i\le1) pointwise. More specifically (\int_Q\gamma_i\le2-a_i) by the degree cap on U_i. If (X_i=\int_Q\chi\gamma_i), we obtain (\sum X_i\le R), (X_1\le 2-r). Let (P_*=\prod_{i\ge3}(2-a_i)). The product bound used with (z_i=\gamma_i/(2-a_i)\in[0,1]) gives the rooted count at least
$$
 P_*(2-r)(2-q)\Big(R-\sum_i\frac{X_i}{2-a_i}\Big).\tag{3}
$$
If r≥a_0, then R≥2−r and the sum is at most
$$
 \frac{X_1}{2-r}+\frac{R-X_1}{2-q}
 \le 1+\frac{r-a_0}{2-q}.
$$
Consequently (3) is at least (P_*(2-r)(2-r-q-a_0+a_0q)\ge P_*(2-s)); both (2-r\ge1) and (2-r-q-a_0\ge2-s\ge1).
If r≤a_0, the sum in (3) is at most R/(2−r), giving (P_*R(1-r)(2-q)). Since 2r+q≤a_0+r+q≤1, the last two factors satisfy ((1-r)(2-q)\ge1), so again the answer is at least (P_*(2-s)).

This calculation does **not** ignore extra pages in the rooted budget. All pages contribute to ΣX_i and s. After that integration the extra *scalar prefactor* remains, and the same product inequality gives
$$
 P_* \ge 2^{t-2}(1-\tfrac12\sum_{i\ge3}a_i)\ge 2^{t-3}.
$$
The stronger P_*≥1 also holds. Thus the bare pole message is at least (2^{t-3}(2-s)), and at least 2−s even for t=2.

## Rooted book bound at a page, t≥3

Fix z in a page U_j. Let s be its degree to the two poles, so s≤1. Trim the two pole measures by compatibility with z. The new masses p,q are individually at most 2 and at least 1, with (p+q=4-s\ge3). The chord f is unchanged as a function, and its new row/column degrees are no larger than the old degrees. The other t−1 page factors satisfy (1). Formula (2) applies to their total A,B in the trimmed measures.

The collision debit is at most Σα_iβ_i in the trimmed measures, with (0\le c_i=\alpha_i+\beta_i\le2) and (S=\sum_i c_i\le p+q). Hence (\sum_i\alpha_i\beta_i\le\frac14\sum_i c_i^2). For 2≤S≤4 the sum of squares is at most (4+(S-2)^2). One proof is the inductive cap (F(T)=T^2) for T≤2 and (F(T)=4+(T-2)^2) otherwise. For a∈[0,2], (a^2+F(T)\le F(T+a)): below 2 the gap is 2aT, across 2 it is (2(2-a)(2-T)), and above 2 it is (2a(T-2)). For S≤2 the sum of squares is at most 4. In both cases the debit is at most (1+(p+q-2)^2/4). Therefore the rooted count is at least
$$
 2^{t-3}\big[pq-1-(p+q-2)^2/4\big]\ge
 2^{t-3}\tfrac34(2-s).
$$
For the last inequality put u=p+q−2∈[1,2], use pq≥2u by (2−p)(2−q)≥0, and note that (2u-1-u^2/4-3u/4=(u-1)(4-u)/4\ge0).

## Mixed-block assembly

Let c=3/4. Root the part/block incidence tree at a part. At a fixed parent part choice v, a single child block with its descendants has available spend s(v) for that branch; the induction invariant is conditional normalized count ≥c(2−s(v)). The earlier cactus proof supplies this invariant for edge and cycle blocks with arbitrary descendant messages obeying that very same invariant. The relevant facts are: distinct child blocks multiply given their shared choice; if k≥1 branches spend a total S≤1 then their product is at least
$$
 c^k\prod_i(2-s_i)\ge c(2c)^{k-1}(2-S).
$$
It is therefore always at least c, and if a choice has degree t within the parent block and is marked (has any descendant block), its descendant product is at least c(1+t). These are the precise inputs to the rooted edge/cycle argument. The only cycle replacement needed in that argument is the prior distinct-endpoint path suppression when there is just one marked adjacent nonroot part; all its other internal parts are unmarked. The proofs of those earlier steps are identified in HANDOFF.md.

For a book child block, every nonroot vertex has descendants with factor at least c, using 1 when absent. We may consequently replace all t+1 factors by c pointwise, multiply the bare rooted estimate, and get at least
$$
 c^{t+1}2^{t-3}c(2-s)
\ge c(2-s)\qquad(t\ge6).
$$
Indeed (2^{6-3}(3/4)^7=2187/2048>1), and increasing t multiplies by 3/2. This uses the full bare-root budget, not a re-normalized individual induced subgraph. The weighted powers absorb arbitrary numbers and positions of attached branches. Thus the usual cactus invariant is preserved in the larger block class.

A smaller book with t≥3 can also be used if its number k of **nonroot marked** parts satisfies (2^{t-3}c^k\ge1); here one retains the exact 1 at each unmarked part rather than multiplying by c. Since the parent part of a book in a multi-block component is already a cut part, it suffices to require at most 1, 3, or 5 cut parts in a t=3, 4, or 5 book, respectively. In other words, k may be at most 0, 2, or 4. Standalone books do not require this condition. When t=2, if all cut parts of that book are poles, any entry from the parent is through a pole and at most one other choice is marked. The bare pole estimate ≥2−s proved above is enough for the same invariant. This last case includes a diamond (K_{2,2} with the pole chord) attached on either or both poles.


An isolated part contributes 2. An isolated edge or cycle contributes at least 2 by the earlier argument (a cycle can be closed by summing the two endpoint slacks along its path). The isolated-book bound gives at least 2 independently of the rooted invariant. If there are at least two blocks in a connected component, root at a part incident with r≥2 blocks, integrate its mass 2 and use the branch product inequality with total S≤1. This yields (2c(2c)^{r-1}\ge9/4). Distinct components multiply.

## What is and is not verified

This is a paper-level arbitrary-real argument using earlier paper-level cactus/path graph assembly. BookArithmetic.lean kernel-checks the rational scalar/list core, including the finite-list product inequality, square concentration, rooted pole discharges, rooted page arithmetic, and block-absorption threshold. It does not formalize the entire combinatorial theorem or the official statement. The deterministic independent Python checker tests weighted exact sums and fully brute-force cross-checks small mixed block examples; no floating-point decisions, trusted oracle, platform writes, claims or official verification. The original graph-count conjecture and more densely marked low-page book branches are open here. No claim of priority beyond the public predecessors checked.
