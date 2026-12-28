# Stable outer-rank deletions with a growing edge window

Paper theorem; exact discrete replay accompanies it. This is not a stock Lean submission, a general H2 solution, or a publication-priority claim.

Let a,d,p≥0 with a,p≥d−1. Let B be all vertices of the n=a+d+p cube of ranks a through a+d. Given an integer r≥2, suppose either d≥120 r³ or d≥240 r² ln(2r). Delete ANY subset H of the r+1 lowest rank levels a..a+r of B. The resulting function cannot have more prime faces than B. By reflection the same is true when all deletions are from the upper r+1 levels instead. This is an arbitrary single-edge deletion pattern; there is no cardinality, distance, or small common-coordinate restriction. One must not infer arbitrary simultaneous deletions at both ends of the same run.

The bound a,p≥d−1 is precisely the RunCap condition for each accepted rank run of any symmetric maximizer (proved earlier in the Lean stack). Distinct runs are separated by false ranks; deleting vertices cannot introduce a face spanning such a gap, and each run's prime count contributes independently. Thus each sufficiently wide run of a symmetric maximizer may independently undergo this arbitrarily large one-edge deletion, with the choice of edge allowed to differ from run to run. The theorem makes no statement about altering narrower runs not already covered by separate results. The explicit logarithmic threshold allows a growing edge width of order sqrt(d/log d).

## 1. Old-box weight and common coordinates

A full belt has W=C(n,a+d)C(a+d,a) old d-boxes between ranks a and a+d. Every global prime [C,E] of B\H survives as a local prime in each containing old box: a larger local true face would also be a larger global true face. If the face fixes i extra ones and j extra zeros inside the old box, it appears in exactly C(a+i,i)C(p+j,j) boxes (choose the two old endpoints), so charge the reciprocal to each. The global count is bounded by the sum of local weighted prime masses. In any old box the holes are vertices of local rank ≤r, because its minimum rank is a. An empty local set of holes has mass one.

Fix a box with holes. Of its d free coordinates, let e be the number whose values vary among the holes. For each of the d−e coordinates common to all holes the facet opposite that value is a prime; any contained face fixing that coordinate opposite lies inside this facet, and fixing it equal to the holes cannot be prime because the other half has no holes. Consequently all other primes leave all these common coordinates free and correspond to primes in the projected e-cube. Each clean facet costs at most 1/d, by a,p≥d−1. The projected holes still have support size ≤r. They vary on each of the e coordinates, so no remaining codimension-one facet is true. When e=0 the sole projected vertex is a hole, and when e=1 both vertices are holes; these cases contribute no residual primes. The proof for e≥2 follows. We do not flip any of the projected bits: positive support retains its original local meaning.

In the e-cube write a candidate prime by its positive fixed set L and disjoint zero set J, with i=|L|, j=|J|, s=i+j. Denote the projected holes by a family of subsets. A face is true iff no hole containing L avoids J. Its prime condition supplies witnesses upon freeing any fixed bit. Its weight is bounded by 1/[C(d−1+i,i)C(d−1+j,j)].

## 2. Mixed LYM for zero-free and one-zero primes

Choose a uniformly random maximal chain of positive supports in the e-cube (prefixes of a uniform coordinate permutation). A zero-free prime is exactly a support S with no containing hole, such that every one-element deletion of S is contained in a hole. It appears on the chain with probability 1/C(e,s).

A one-zero prime has L=S\{z}, J={z}. Truth means every hole containing L also contains z. Freeing z supplies at least one hole containing L, so this implication is not vacuous and S itself is supported by a hole. For every i∈L, freeing i while retaining z=0 supplies a hole containing L\{i} and not containing z. Thus the antecedent L is minimal for forcing z. Say this marked prime is visible if the chain sees S and z was its last added coordinate; probability is 1/[s C(e,s)].

These events are pairwise disjoint on a chain. A visible unsupported support cannot be followed by another minimal unsupported support (remove any coordinate after that first set), or by a marked supported one. At the same size the unsupported and supported events are distinct; only the chain's one last addition can be the mark. If a visible implication mark appends forced z to L, every later support S' (and every later marked antecedent L') contains L∪{z}. Removing the earlier z still leaves all of L. Any hole containing that smaller set contains L and therefore z, so removing z leaves **the identical containing-hole family**, not merely a larger family. A later unsupported support cannot be minimal, and a later marked antecedent cannot supply its required witness upon freeing the earlier z. This also handles consecutive marks, since the later antecedent is the immediately preceding prefix. There is therefore at most one event of either kind.

For s≥2 the ratio of a zero-free prime's weight to its visibility probability is at most C(e,s)/C(d−1+s,s), whose successive ratio is (e−s)/(d+s). The analogous ratio for a one-zero prime is sC(e,s)/[d C(d+s−2,s−1)], whose successive ratio is (e−s)/(d+s−1). Both decrease in s, and at s=2 are at most e(e−1)/d². Thus the combined mass with at most one fixed zero is at most e(e−1)/d². After the clean facets, the margin remaining to one is
    e/d − e(e−1)/d² = e(d−e+1)/d² ≥ 1/d,
because e(d−e+1)−d=(e−1)(d−e)≥0.

## 3. Two or more zero literals: one witness tree shared across ranks

For a fixed L, any nonempty fixed zero set J of a prime is an inclusion-minimal hitting set for the link of L, namely the projections H'\L of holes H' containing L. Truth gives hitting and freeing a zero proves minimality. The link has sets of size at most r. A prime with any fixed zero has i=|L|≤r, because freeing one fixed zero supplies a containing hole. If its link includes the empty set, there is no feasible hitting set and no such prime. The fixed-J sets for each L are an antichain.

For the low-j budget, use a single r-ary branching tree for each positive-support chain, shared across ALL L on that chain. Give each hole its deepest prefix length on the chain. At a node of already chosen zeros J', if there are holes avoiding J', choose one with greatest prefix length (ties deterministically), and branch by adding one of that hole's coordinates. There are at most r children. For a prime (L,J) with chain prefix L of rank i, among the holes that avoid all of J the maximal prefix length is exactly i−1 (take −1 if no such hole). Truth gives <i; if i>0, freeing the last-added positive coordinate gives a hole with prefix length at least i−1 that avoids J. Hence for a given J at most one i can be the prime's visible rank.

Every such J has a path to depth j in the tree. For a proper subset J'⊊J, select z∈J\J'. Freeing z from the prime produced a hole that contains L and avoids J\{z}, hence also avoids J'. The deepest chosen hole at node J' has prefix length at least i, which is strictly greater than the maximal length for holes avoiding all of J. Thus it intersects J, and avoids J', so a child adds a new element of J. Follow such children until J is reached. This cannot be thwarted by an empty hole: the prescribed deepest hole at an intermediate node necessarily intersects J. Different prime occurrences at depth j on this chain have distinct J, so there are no more than r^j.

For each prime, the probability that the chain sees L is 1/C(e,i), at least its factor 1/C(d−1+i,i). In expectation, the mass for j below a cut can therefore be bounded by the maximum across chains of the sum of 1/C(d−1+j,j) over those occurrences. Put t=floor(d/(2r)) and J₀=t+1. For 2≤j<J₀, the successive ratio of r^j/C(d−1+j,j) is r(j+1)/(d+j)≤1/2 until the cut, so the low-j group contributes at most 2r²/C(d+1,2).

For j≥J₀ use ordinary Boolean LYM on each fixed-L antichain of minimal hitting sets. The sum of the zero-weight factors is bounded by the max_{j≥J₀} C(e−i,j)/C(d−1+j,j), no larger than R=C(d,J₀)/C(d−1+J₀,J₀). Indeed C(d,j)/C(d−1+j,j) decreases in j. Sum over all possible L with i≤r: Σ_i C(e,i)/C(d−1+i,i)≤r+1 (i=0 gives 1, and e≤d≤d−1+i for i≥1). The high-j budget is thus ≤(r+1)R. If the cut exceeds the residual dimension there are simply no high-j terms.

## 4. Explicit constants

At either stated threshold d≥4r, J₀≥2 and d+1≥8r². Therefore
    2r²/C(d+1,2)=4r²/[d(d+1)] ≤ 1/(2d).
The product R=∏_{t=0}^{J₀−1}(d−t)/(d+t) is bounded by exp(−J₀²/(6d))≤exp(−d/(24r²)). For t≥ceil(J₀/2) each ratio is ≤exp(−2t/(d+t))≤exp(−J₀/(2d)); there are at least floor(J₀/2)≥J₀/3 such factors, giving the first bound. J₀>d/(2r) gives the second.

The function d↦d exp(−d/(24r²)) is decreasing past d=24r². For d₀=120r³,
    2d₀(r+1) exp(−d₀/(24r²)) ≤480r⁴ exp(−5r) ≤7680 exp(−10)<1.
The last bound uses that r⁴ exp(−5r) decreases for r≥2, and exp(10)>(8/3)^10>7680. For d₀=240r² ln(2r),
    2d₀(r+1) exp(−d₀/(24r²))
    ≤960r³ ln(2r)/(2r)^10 ≤ (15/16) ln(2r)/r^7 <1,
using ln(2r)≤2r and r≥2. Thus (r+1)R≤1/(2d) at either threshold. The entire high-and-low zero budget fits the reserve 1/d. Each old box therefore weighs at most one, finishing the proof.
