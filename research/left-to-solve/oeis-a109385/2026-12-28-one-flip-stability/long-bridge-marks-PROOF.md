# A general long-bridge inequality and a finite reduction for width two

Work in the symmetric-optimal truth set F on the n-cube. Suppose one false rank t separates true runs [a,t−1] and [t+1,b]. Let u=t, v=n−t, ℓ=t−1−a, r=b−t−1, c=C(u−1,ℓ), d=C(v−1,r). The run caps are u≥2ℓ, v≥2r. Let A be any selected family of rank-u sets, M=|A|. There is no cap on A. We prove arbitrary stability when r≥u and
    u(u+1) [ c/(v d) + (Σ_{i=0}^ℓ C(u−1,i))/((v−r)(r+1)) ] ≤ 1.   (1)
Complementation gives the reversed orientation. By the exact symmetric-profile classification every positive-width bridge can be oriented smaller left, with r=u or u+1. The remaining inequality is sufficient, not necessary.

## Lower losses and upper deficiency

For each candidate lower endpoint L of rank a, use the p_0-uniform link, p_0=ℓ+1, whose edges are the sets X−L for X∈A containing L. An endpoint candidate [L,X] fails primality iff its link edge is in a full (p_0+1)-vertex simplex (all p_0-subsets are edges): this simplex is exactly the required upward immediate extension crossing rank t. Let M_0^Σ count the surviving edges in no simplex, summed over all links. The exact lower old-and-new difference is M_0^Σ−c|∂⁻A| and is at most M_0^Σ. The c old faces per lower anchor are precisely those whose former maximum can extend toward a selected X.

Let N_j count rank-(u+1) anchors with j neighbors in A, and define D=Σ_{j≥1}(u+1−j)N_j. Since v M=Σ jN_j, the usual upper difference before upper endpoint rejections is
    R=d[vM/(r+1)−Σ N_j]
     =−d M v(r−u)/[(u+1)(r+1)]−dD/(u+1) ≤ −dD/(u+1).
For each surviving lower link edge (L,X), consider any H⊃X of rank u+1. Its u alternative substitutions for X give j−1 selected alternatives when H has degree j. At least C(j−1,p_0) of the C(u,p_0) possible link edges containing X form a simplex within H, one for each p_0 selected substitution directions. Thus
    v M_0^Σ ≤ Σ_j j[C(u,p_0)−C(j−1,p_0)] N_j ≤ u c D.            (2)
The last inequality sums successive binomial differences C(k,p_0−1)≤c for j−1≤k≤u−1, omits the zero term for j=u+1, and uses j≤u for deficient anchors.

## The end-reaching crossing faces are fully paid

A crossing face [L,U] has p=u−|L|≥1 and q=|U|−u≥1, bounded by p≤ℓ+1, q≤r+1. Fix a prime reaching the upper boundary, q=r+1. Charge its unit count equally to its C(p+q,p−1) lower anchors Y of rank u−1. For a fixed full star (Y,U), the prime lower endpoints L⊆Y form an antichain (their upper endpoint is fixed). Random-chain LYM on the u−1 coordinates of Y gives Σ 1/C(u−1,p−1)≤1. As p+q≥u−1, each actual charge 1/C(p+q,p−1) is no larger. Every full star is charged at most one across all crossing shapes p, not a sum of separately optimized shape bounds.

Each such star invalidates r+2 upper endpoint candidates [X,U] with Y⊂X⊆U. Any one upper candidate is invalidated by at most u stars, one per fixed-one bit of X that can be freed downwards. Since r+2≥u, the upper candidate rejections pay all end-reaching crossing primes.

## Short crossing primes and an upper-chain mark

Consider a prime C=[L,U] whose q lies in [1,r]. For each of the v−q coordinates j outside U, the immediate extension to U+j remains within the available exterior ranks but is not true by primality. Hence at least one missing rank-u vertex Y+j occurs there, with rank-(u−1) anchor Y in [L,U]. Fix one such witness Y per j. There are exactly q+1 original rank-u vertices X covering Y within C, all selected. Charge each mark (Y,X,j) by 1/[(v−q)(q+1)]. Its full charge is one per C. A mark is in bijection with an ordered pair of one selected X and one missing Y+j under the rank-(u+1) anchor X+j, by intersection and union. There are Σ_j j(u+1−j)N_j≤uD possible distinct marks.

Fix a mark (Y,X,j) and the lower endpoint L⊆Y. For primes charging this mark the sets U−X form an antichain among the v−1 coordinates outside X other than j, since their lower endpoint is fixed. Random-chain LYM gives Σ 1/C(v−1,q)≤1. Hence their actual charge is at most the maximum of C(v−1,q)/[(v−q)(q+1)] over 1≤q≤r. This ratio is C(v+1,q+1)/[v(v+1)], nondecreasing to r when v≥2r (a two-middle-ranks tie is allowed), so the maximum is d/[(v−r)(r+1)]. There are at most Σ_{i=0}^ℓ C(u−1,i) choices of L per mark by counting omitted elements of Y. Therefore
    P_short ≤ u D (Σ_{i=0}^ℓ C(u−1,i)) d/[(v−r)(r+1)].           (3)
The categories are exhaustive: unchanged old faces outside the neighboring runs, the old losses and net endpoint gains in them, and the two crossing groups. Equations (2) and (3) are paid by −R under (1), including D=0. This proves the criterion.

## Width-two reduction using the exact symmetric profile classification

A bridge with narrower width two has u∈{5,6}, wider width r∈{u,u+1}. Smaller width, fewer true neighbors, and ranks within distance four of an end were handled unconditionally in separate proofs. Here v≥2r and d≥C(v−1,u), and (v−r)(r+1)≥(v−u)(u+1): the integer product rises from r=u up to the middle, with equality permitted at its last step. Thus (1) is no harder than
    u(u+1)C(u−1,2)/(v C(v−1,u)) + u Σ_{i=0}^2 C(u−1,i)/(v−u) ≤ 1.
At u=5,v≥61 the first term ≤180/(61·252)<1/56, since C(60,5)≥252, and the second ≤55/56. At u=6,v≥103 the first term ≤420/(103·462)<1/97, since C(v−1,6)≥462, and the second ≤96/97. The terms decrease with v. Therefore any uncovered width-two bridge has n≤65 for u=5 or n≤108 for u=6. The companion exact DP enumerates every symmetric-maximizing profile in this finite range and checks (1) by integer cross multiplication, leaving 32 distinct oriented local tuples for which this bound is inconclusive. Each still poses an inequality for all subsets of its often huge rank, not a small-family finite proof.

Equations (1)–(3) are all-dimensional combinatorial statements for one false rank. This is not a theorem for arbitrary rank combinations, arbitrary deletions, or the full asymmetric remainder. Neither the sufficient criterion nor a sampled face census justifies classifying an inconclusive tuple as solved.

## A separate one-direction degree criterion, allowing unbounded lower degrees

Suppose only the upper anchor degrees are ≤K, where 1≤K≤u+1; there is no bound at lower anchors. Continue to assume r≥u. Put P=min(ℓ+1,K−1). In every crossing face p≤P: fixing a selected middle vertex X and one upward free bit j, the common rank-(u+1) anchor X+j contains X and the p distinct swap alternatives associated to the downward free bits, so p+1≤K. End-reaching crossing primes are paid as above. For short crossing primes, split the score of [L,U] equally over its C(p+q,p) selected middle vertices X. Fix X and its p omitted bits X−L. The possible upper free sets U−X form an antichain on v coordinates. By random-chain LYM their total actual charge is at most max_{1≤q≤r} C(v,q)/C(p+q,p). For every p≤u≤r this implies
    C(u,p) max_{1≤q≤r} C(v,q)/C(p+q,p) ≤ C(v,r) ≤ 2d.
If p+q≥r then C(u,p)≤C(p+q,p) and C(v,q)≤C(v,r). Otherwise increase q until r−p: the ratio C(v,q)/C(p+q,p) changes by factor (v−q)/(p+q+1)≥1 on this range because v≥2r. At q=r−p the same comparison holds. Thus P_short≤2dMP. The raw lower gains are at most M C(u,ℓ+1)≤dM, since d≥C(2r−1,r) bounds every binomial coefficient on a set of at most u elements (u≤r). Upper incidence gives |∂⁺A|≥vM/K, so Δ≤0 whenever
    v(1/K−1/(r+1)) ≥ 1+2P.                                      (4)
In particular r≥K²+K/2 suffices by v≥2r, since 2r/K−2≥2K−1≥1+2P. This new condition imposes only a bound on one anchor direction. It is separate from (1); it does not remove the 32 genuinely unconstrained width-two cases.
