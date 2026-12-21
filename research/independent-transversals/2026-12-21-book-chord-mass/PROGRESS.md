# Exact chord-mass tradeoff in independent transversals of a book
There are two pole parts P,Q, plus m>=2 page parts joined only to the pole parts; P and Q may also be joined. Every part has size 2d and max interpart degree is at most d, d>=1. Normalize counting measure by d. Let M be the normalized chord mass (number of P-Q edges divided by d²), between 0 and 2. The normalized transversal count is at least
```
2^(m−2) * (2+4M−2M²)   for 0<=M<=1,
2^(m−2) * 4M            for 1<=M<=2.
```
Multiply by d^(m+2) for ordinary counts. This improves the older chord bound 2^(m−2)(2+2M) (personal PR #275), strictly except at M=0 and M=1. The new function is sharp for every discrete M=k/d (0<=k<=2d), not asserted exact at other M values.

Let f be the chord adjacency kernel, a,b its marginal degrees, u_i(x),v_i(y) the pole-to-page normalized neighbor masses for page i, and alpha_i,beta_i their pole integrals. Define
A=integral (1−f)(2−sum u_i)(2−sum v_i),
D=integral (1−f) sum_i u_i v_i.
The two-pole product chord inequality from the earlier book work (apply the product union bound to each pole's vector of page masses in turn) gives normalized count >=2^(m−2)(A−D); the 1−f factor is exactly the restriction to compatible poles. Nonnegative masses give D<=sum alpha_i beta_i. If T=2−M then each pole total page spend integral is <=T. Each alpha_i+beta_i<=2 by the page degree cap averaged over a page of mass 2. With c_i=(alpha_i+beta_i)/2, one gets D<=sum c_i², 0<=c_i<=1, sum c_i<=T. Concentrating all possible mass at endpoints gives D<=T² if T<=1 and D<=1+(T−1)^2 if 1<=T<=2.

Since each pole degree is capped, A>=integral (1−f)(1+a)(1+b). Set I=integral f a b, S=integral f(1−a)(1−b)>=0. Expanding and using equal total integrals M for both marginals gives the last expression exactly 4+2M+M²−2I+S. Because f<=1 and a,b<=1, I<=min(M,M²), the second bound integrating a(x)b(y) without f. Combine this with the two branches of the D bound to obtain the displayed formula.

## Sharp templates
For 0<=M<=1, use a complete P-Q chord between pole pools P0 of mass M and Q0 of mass 1. The remaining pools P1,P2 have masses 1,1−M and remaining Q1 mass 1. On page 1, join P1 and Q1 completely to disjoint halves, each mass 1. On page 2, join P2 to one unit-mass set and Q0 to a disjoint set of mass 1−M; other vertices isolated. All degrees are at most one; when M=k/d the sizes are integer numbers of original vertices. Compatible poles have disjoint page neighborhoods whenever they land on a common page, and both have concentrated page spend. I=M² and D=1+(1−M)^2 attain the algebra bounds (for M=0 this is the familiar C4 arms).
For 1<=M<=2, use a d-regular bipartite chord between k=Md vertices on each pole; for example contiguous shifts on Z/kZ realize it. Join the remaining pole pools, each of mass T, to disjoint unit halves of a common page, and leave every other page isolated. Here I=M, D=T² and all inequalities are equalities. The end M=2 has no page edges and at M=1 one obtains the triangle of complete arms. These are existence templates, not a classification of all intermediate equality cases.

For unweighted M>=1, a paper improvement when e is the number of chord edges with nonzero remainder r=e mod d: each degree marginal satisfies integral a²<=M−r(d−r)/d³ and integral a³<=M−r(d²−r²)/d⁴ by cap-concentration of integer degrees. Since I<=1/2(integral a³+integral b³) via 2ab<=a²+b² and integrating f, the uncombined lower bound 4+3M+M²−integral a²−integral b²−I for A improves the high branch by 2^(m−2)[2r(d−r)/d³+r(d²−r²)/d⁴]. No sharpness claimed for this remainder term.

Lean 4.33.1 verifies seven auxiliary arithmetic facts; the counting, integration and general constructions are paper arguments. Exact Python checks 840 tight constructions, 240 additional graphs and 62 direct alternate enumerations. No full official target or stock OMA verification asserted.
