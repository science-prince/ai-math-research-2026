# H2 obstruction: strongly nonorientable truth sets with essentially full central mass

This gives a rigorous family inside the unresolved asymmetric case of A109385. It is not a counterexample to the unrestricted conjecture, nor a computation of the exact prime count of this family. It rules out a strategy asserting a uniform multiplicative score loss merely from nonorientability, even after excluding one- and two-vertex edits and even when many coordinates have to be exceptional.

## Exact definition of orientation exceptions

For each square supported on two distinct coordinates i,j, fix all other input bits. If it has exactly three true vertices, let (a_i,a_j) be the bits of its sole false vertex in the original coordinates. After complementing any chosen input-mask bits (s_i), the square is complete under increasing two-step paths iff the false vertex is an endpoint, equivalently
  s_i XOR s_j = a_i XOR a_j.
Indeed both possible middle vertices are tested by swapping the roles of i,j. Squares with fewer than three true vertices cannot violate the rule, and squares with four cannot violate it. Thus common complete-diamond orientation is equivalent to satisfying the signed pair constraints from all three-true squares. This known signed formulation is credited to prior personal #321.

An exceptional set E means that all constraints *incident to a coordinate in E* are ignored. Every constraint on a pair disjoint from E is still required, for every assignment of the other coordinates, including every assignment on E. Equivalently each cofactor after fixing E must satisfy the increasing-diamond rule in one common orientation of all ordinary coordinates; it is not enough to restrict to one particular input subcube or allow separate orientations for different cofactors. The minimum size of E is not a truth-table edit distance.

## Construction and bound

Take n=3m with m>=6 and the original (uncomplemented) symmetric maximizing profile having 1-ranks exactly its well-defined greedy runs. Its central run is [m,2m], with rank m-1 and rank 2m+1 false; its first left tail run is [ceil((m-2)/2),m-2]. Write t=m-3. For m>=6, t>=3 and
  ceil((m-2)/2) <= t-1 < t < t+1=m-2,
so ranks t-1, t, t+1 belong to that left run. This includes the endpoint m=6: t=3 and the tail [2,4].

Choose a fixed (t-2)-subset C and six distinct additional coordinates p_0,...,p_5. Delete exactly the three vertices
  C union {p_0,p_1}, C union {p_2,p_3}, C union {p_4,p_5}.
These have rank t and pairwise Hamming distance 4. Call the new truth set F. The rank still has more than three remaining true vertices (n>=18 and 3<=t<n/2), so F is asymmetric and differs from EVERY symmetric truth set in at least three entries: the rank-t cost is exactly three if that rank is true in the comparison, and otherwise C(n,t)-3. It is fully binate. For each coordinate, a rising edge from rank m-1 to m and a falling edge from rank 2m to 2m+1 witness the two directions; ranks in these four layers are unchanged and the lower endpoints can be chosen to exclude the coordinate.

For each pair i,j, choose a bottom vertex at rank m-1 excluding both i,j. Its upper edge endpoints and top vertex have ranks m,m,m+1 and are true, while the bottom is false. This imposes s_i XOR s_j=0 for every pair. Now fix one of the deleted vertices x, and take i in x and j outside x. Use bottom vertex x\{i}. The two middle vertices are x and x\{i} union {j}; the second is true because it is a distance-two neighbor of x and hence none of the three deletions. The bottom and top are true at ranks t-1 and t+1. This imposes s_i XOR s_j=1 for every pair with one coordinate in x and the other outside. Since |x|=t<=n-t, deleting fewer than t coordinates leaves at least one coordinate from each side and hence two contradictory constraints on that pair. Therefore at least t=m-3 exceptional coordinates are necessary. In particular there is no single common orientation.

All old central prime faces remain prime: they have no vertices off ranks [m,2m], so remain implicants after the deletions, and deleting true vertices cannot create an extension of an implicant that was maximal before. Thus
  primeCount(F) >= P(n) = (3m)!/(m!)^3.
Using the separately proved central concentration asymptotic, P(n)/S(n)=1-O(2^(-n/3)), where S(n) is the exact symmetric optimum. Consequently no fixed epsilon>0 can give primeCount <= (1-epsilon) S(n) uniformly for this nonorientable class, even with min exceptional set linear in n and exact (at least three) distance from symmetric functions. A separate exact asymmetric upper bound is supplied by the weighted-cap terminal-band theorem: each affected top k-set (k=m-2) sees at most one deleted facet, because distinct facets of one k-set have Hamming distance two. It loses exactly C(k-1,ceil(k/2)) centered top keys, and there are 3(n-k+1) disjoint affected k-sets. Thus primeCount(F) is strictly below S(n), by at least (5/9) times this aggregate deficit, via that theorem. This extra upper bound is specific to this family. A finite replay verifies all rank and square witnesses in multiple dimensions, but the argument above is not limited to the replay dimensions.

## Why it matters for the remaining strategy

The obstruction can live fully in a thin peripheral rank while the near-total central mass is unchanged. A viable sign/structure argument therefore has to localize the *mass* of defective regions, not estimate loss from the mere count of conflicting coordinate signs. A useful complementary goal is the sharp truncated-bound problem: inside ranks <=k when k is small relative to n, bound arbitrary prime counts by the one-tail scalar B_n(k). Then functions with an intact symmetric central band and false adjacent boundary ranks would be settled by exact splitting into its central band and two truncated tails. This last truncated statement is an open direction here, not asserted.
