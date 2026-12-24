# Seven rounds is optimal for 42 golfers in sextets

## Scope and result

Every round splits 42 players into seven groups of six. A pair may share a group in at most one round. The optimal number of rounds is **seven**.

This is one of the cases explicitly posed in Ed Pegg's 2011 [Math StackExchange question](https://math.stackexchange.com/questions/69325/social-golfer-problem-quintets), despite the word “Quintets” in its title. It is **not** the exact proposition registered in [Left to Solve's MSE-69325 Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mse-69325.lean), which concerns 25 golfers in groups of five and already has proofs. Do not submit this as a solution to that proposition. This note does not resolve the other numerical cases in Pegg's post.

The seven-round construction is standard. [Miller, Valkov and Abel, Symmetry 18 (2026), 269, Table 4](https://www.mdpi.com/2073-8994/18/2/269) report RTD(6,7) for seven rounds and the counting upper bound of eight. We give a uniform proof excluding eight. Searches for the specific 42-player case and its formulation as a 6-RGDD of type 2²¹ did not locate a prior direct exclusion. This is not a claim of publication priority or a complete literature audit. Meinolf Sellmann's [2002 doctoral dissertation, §8.5](https://digital.ub.uni-paderborn.de/hsmig/content/titleinfo/2798/full.pdf#page=177) already excludes seven rounds for 30 golfers in quintets; we recover that result, not claim it as new.

## 1. Rigidity of a schedule one meeting short per player

Let k≥3, m=k+2. Suppose a schedule on k(k+1) players has m rounds with k+1 groups of k each. Each player has exactly (k+2)(k−1)=k(k+1)−2 distinct opponents, so misses one and only one other player, its **mate**. The mate map is a fixed-point-free involution.

Make a graph B whose vertices are the groups, regarded as tagged by their rounds. Join exactly the groups from different rounds that are disjoint. A pair of groups in different rounds intersects in at most one player. Thus each group meets k distinct groups of any other round and has exactly one neighbor in that round. The edges between any two specified rounds form a perfect matching.

For groups A,C from different rounds define t=|A∩C|, c=|N(A)∩N(C)|, and L=the number of ordered (p,q) in A×C such that p,q are mates. Here t∈{0,1}. Count triples (p,q,r) in which p,q share a group in round r, allowing p=q. Over pairs the count is k²+(m−1)t−L: a nonmate distinct pair is counted once, a mate pair not at all, and each common player is counted in all m rounds. Over rounds, the rounds of A,C give kt each. In any of the other m−2=k rounds, the groups meeting A are all but its unique disjoint neighbor in that round, and likewise for C. There are k−1 groups meeting both, plus one if the two omitted groups agree. Each such group contributes exactly one ordered pair. The count is therefore 2kt+k(k−1)+c. Equating gives
```
L = k − (k−1)t − c.
```
In particular any intersecting pair of groups from different rounds has at most one common graph neighbor.

Fix A. For each player p in A, its mate q belongs to no group A itself, and encounters each of the k−1 other players of A in a different round outside A's round: a group in a different round cannot contain two players of A. So in exactly two of the k+1 rounds outside A's round, the group of q is disjoint from A. Summing across p gives Σ_{C∈N(A)} L(A,C)=2k. The above identity with t=0 then gives Σ_{C∈N(A)} |N(A)∩N(C)|=k(k−1). This is the sum of the degrees within the induced graph on N(A), so that graph has binom(k,2) edges.

The induced graph on N(A) has no induced three-vertex path: its endpoints, from distinct rounds, would be a nonadjacent pair with two common neighbors (A and the middle vertex). A graph with no induced three-vertex path is a disjoint union of cliques, since a shortest path between nonadjacent vertices within a connected component would give such a path. Here the clique sizes sum to k+1. If all sizes are at most k−1, transferring one vertex from a smaller positive part to a largest part until the latter reaches k−1 never decreases the number of edges. Indeed if the sizes are a≥b, the change is a−b+1>0. The remaining two vertices contribute at most one edge, giving binom(k−1,2)+1<binom(k,2) for k≥3. A part of size k+1 gives too many edges. Hence the neighborhood is exactly a k-clique and an isolated vertex.

Each vertex now lies in exactly one (k+1)-clique. These cliques partition B, since all members of a (k+1)-clique must recognize it as their unique one. There are m cliques, each containing one vertex in each of k+1 distinct rounds. Exactly one clique misses each round: a round has k+1=m−1 vertices in distinct cliques. Label a vertex (a,b) where a is the round its clique misses and b is its actual round, so all a≠b occur. Its neighbors are the vertices sharing a other than itself, plus exactly (b,a): the single round a omitted by its clique supplies the outside neighbor, and reversing the same argument at that neighbor shows its omitted round must be b.

A player specifies the word f(b)=a when its group in round b is (a,b). The word is a permutation, since two groups in one clique are disjoint, and there are m rounds and m cliques. It has no fixed points and no 2-cycles, by the group labels and disjointness of reciprocal vertices. Let g be its mate's permutation. If f(b)=a and g(a)=u≠b, groups A=(a,b) and C=(u,a) are nonadjacent, so t=1, but share the graph neighbor (a,u). The counting identity forces L=0, contradicting the chosen mates in those groups. Thus g(a)=b, that is, g=f⁻¹.

There are d=k(k+1)/2=binom(m−1,2) mate pairs. For two different mate pairs, choose permutations f and h representing them. Their players are not mates, so f,h agree once and f,h⁻¹ agree once (equal word entries in the same round are exactly group encounters). Consequently the two directed cycle covers b→f(b), b→h(b) share exactly one undirected edge traversed in the same direction and one traversed oppositely. These edges are distinct since all cycles have length at least three. This argument uses no symmetry assumption on the schedule.

## 2. First upper bound: the integral cycle lattice

Fix the reference orientation from smaller to larger vertex on K_m with vertices 0,…,m−1. From each mate pair take the signed edge vector of one representative: +1 on arcs oriented with the reference, −1 against it, 0 if unused. It is an integral circulation, because the directed cycles contribute one incoming and one outgoing edge at every vertex. Its Euclidean squared norm is m. Different mates' pairs yield orthogonal vectors, from the one +1 and one −1 common-edge contribution.

Restricting a circulation to non-star edges (edges {i,j} with 1≤i<j<m) gives an isomorphism from the integer circulation lattice to Z^d. For coordinate (i,j) the inverse basis vector is the directed triangle 0→i→j→0. Each triangle has coefficient 1 on its specified edge and 0 on the other non-star edges. Subtracting the combination matching all these coordinates leaves a circulation supported on the star at 0; at each star leaf the conservation equation forces its only incident coefficient to vanish. This proves both spanning and the integral coordinate bijection.

Write D for the oriented vertex–edge incidence matrix on the non-star vertices of K_(m−1), with the (i,j) column e_i−e_j. Then the Gram matrix of the directed-triangle basis is G=I_d+DᵀD: the non-star part contributes I_d, the star part is exactly D. Moreover DDᵀ=(m−1)I_(m−1)−J_(m−1). Sylvester's determinant identity det(I+DᵀD)=det(I+DDᵀ) follows, for example, by eliminating in both orders in the block matrix with diagonal identity blocks and off-diagonal blocks Dᵀ and −D. Thus det G=det(mI−J)=m^(m−2): the all-ones eigenvector has eigenvalue 1 and the sum-zero space has eigenvalue m.

The square integer coordinate matrix Q of the d signed vectors has QᵀGQ=mI_d by orthogonality. Taking determinants shows
```
(det Q)² = m^(d−(m−2)) = m^((m−2)(m−3)/2).
```
If m≡0 or 1 mod 4 the exponent is odd; hence in those cases m must be a square. At m=8 the required square is 8^15=2^45, impossible. This upper bound uses no design nonexistence theorem.

## 3. Second upper bound: completing a biplane

From a mate pair forget the orientation in the two mutually reversed permutations, obtaining an undirected spanning 2-factor F in K_m. Two different mate pairs have factors sharing exactly two edges as proved above. Each edge {a,b} occurs in exactly k factors: selecting the unique orientation b→a corresponds bijectively to the k people in group (a,b), and no mate pair uses that orientation twice. In particular the factors belonging to different mate pairs are distinct, since m>2.

The prospective biplane has d old points (one for each mate pair) and m new points (one for each round). Make one block per edge e={a,b} of K_m, containing the two endpoints as new points and the k old points whose factors contain e. Add a final block made of all m new points. Each block has size m, and their distinctness follows from the distinct endpoint sets and m>2. There are 1+binom(m,2) blocks and d+m=1+binom(m,2) points. Pair incidences are:
- two old points: in exactly two edge blocks, by the two shared edges;
- an old and a new point: in exactly two edge blocks, by degree two of the factor at that new point;
- two new points: exactly their mutual-edge block and the final all-new block.

This is a symmetric 2-(1+binom(m,2),m,2) design, a biplane. For m=8 its parameters are (29,8,2). By the odd-v Bruck–Ryser–Chowla theorem, such a design would give a nonzero integer solution of z²=6x²+2y², since (29−1)/2 is even. Reference: [S. Chowla and H. J. Ryser, “Combinatorial Problems,” Canadian Journal of Mathematics 2 (1950), 93–99](https://doi.org/10.4153/CJM-1950-009-8).

Reduce modulo 3. As the only squares are 0 and 1, the identity z²≡2y² forces both y,z divisible by 3. Then 9|6x², so x too is divisible by 3. A nonzero solution minimizing |x|+|y|+|z| is contradicted by division by 3. For m=7 the same biplane reduction gives (22,7,2). The even-v part of Bruck–Ryser–Chowla requires m−2=5 to be a square, recovering the known 30-player obstruction.

## 4. Matching lower bound and a family

For 42 players take (a,b) with a∈{0,1,2,3,4,5}⊂F_7 and b∈F_7. In round t∈F_7 put (a,b) into group b+ta. For a given group label and a there is exactly one b, so each round has seven groups of six. Two different players with equal a never meet; with different a, solving the linear equation for t gives exactly one encounter. The usual pair count bounds the number of rounds above by floor(41/5)=8, and either upper-bound proof excludes 8. Thus the optimum is 7.

More generally let q>3 be a prime power with q≡3 mod 4, and put k=q−1 and m=q+1. Over F_q keep q−1 distinct values of a, giving q rounds for q(q−1) players in groups of q−1. Per-player counting bounds r by q+1 because (q−2)(q+1)=q(q−1)−2 and (q−2)(q+2)>q(q−1)−1 for q>3. The lattice obstruction excludes q+1: it is divisible by 4, and if q+1=s² then q=(s−1)(s+1) with s even and the two factors coprime. Because q is a prime power, one factor must be 1, forcing q=3. Hence the optimum is exactly q in this family, including q=7, 11, 19, 23, 27 and 31.

## 5. Independent exact replay and Lean scope

An independent finite corroboration comes from a graph on the inverse-pairs of permutations on m letters with no cycles shorter than three. The test is the two directional agreement counts equal to one. It does not depend on the chosen representative; inverse on both arguments preserves their agreement count, and inverse on only one swaps the two counts. A schedule would yield a clique of size binom(m−1,2). Every nonempty clique can be moved by simultaneous relabeling into the neighborhood of one prechosen root of the same cycle type as any of its vertices. The replay takes a representative for each possible type, enumerates its compatible neighbors, then counts rooted cliques exactly by extending with strictly increasing neighbor indices and intersecting candidate sets. No heuristic pruning is used. For m=8 there are 4,494 inverse-pairs and the three root neighborhoods have 616, 615 and 624 vertices; the maximum clique is 6, far short of 21. For m=7 there are 570 inverse-pairs; the maximum clique is 5, far short of 15. The script also independently verifies all 861 unordered player pairs in the 42-player construction, the exact integer Gram determinant by fraction-free elimination, and all 729 residue triples modulo 9.

Golf42.lean checks the seven-round construction directly on every group and player pair, the counting inequality, the infinite-descent arithmetic statement over all integers, and the concrete nonsquare claims from the two proofs. All 11 axiom audits use at most Lean's standard propext, Classical.choice and Quot.sound; no additional axiom or admitted proof. The abstract graph-rigidity lemma, incidence bridge, cycle-lattice argument and Bruck–Ryser–Chowla theorem are **paper-level**, not claimed kernel-formalized. The Python proof replay is separate from Lean.
