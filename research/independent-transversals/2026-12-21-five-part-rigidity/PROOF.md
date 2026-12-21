# Five parts: rigidity of the minimum and a triangle-free adjacent-rank bound

## Status and exact statements

Let G be a finite simple graph with maximum degree at most d, d a positive integer, whose vertices are partitioned into five parts of size 2d. Let A5 count independent full transversals and let A4 count independent transversals on four of the five parts, summed over the five choices of omitted part.

1. The known five-part lower bound is A5 >= 2d^5. We show that equality holds exactly for the split-cycle construction: every part is split into two pools of size d; the five parts form a cycle with one pool at each endpoint dedicated to each neighboring part; the two facing pools of each cycle edge form K_{d,d}, and there are no other edges. This equality classification does not assume triangle-freeness.
2. If G has no triangle meeting three different parts, then A5/(2d^5) >= A4/(25d^4). This includes arbitrary interface densities; equality is again exactly the split-cycle construction.

The two conclusions are one scoped stage, not a proof of the original all-n conjecture. The second conclusion does not cover a graph with a triangle meeting three parts. Both full proofs here are analytic. The linked Lean files certify the finite motif audit and the scalar rational inequalities, not the full graph theorem or an official Left to Solve import.

## Source and scope audit

- Official task: https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree . The live statement is for all n and d, with maximum degree exactly d and parts of size 2d. It was still open in the checked snapshot.
- Official export: https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt . The 2026-12-21 05:48 UTC snapshot records two 2026-12-19 20:56 UTC comments from Beining Wu giving the five-vertex motif inequality and using the four-part moment estimates to deduce the n=5 lower bound. We use those ingredients and do not claim the old n=5 lower bound. A 2026-12-20 06:31 UTC comment by Cameron and Lyons proposes normalized adjacent-rank monotonicity and reports numerical checks, not a proof at n=5.
- Paper: Wouter Cames van Batenburg, Penny Haxell, Ross J. Kang and Ronen Wdowinski, Conjecture 4 and Theorem 19, https://arxiv.org/html/2611.21966v1#Thmconj4 . The paper proposes uniqueness for n >= 3 and proves the n <= 3 lower bounds. The old construction and conjectured uniqueness are not ours. The extra rigidity and the stated triangle-free case were not in those checked sources; no claim is made about all other literature.
- Previous in-project notes: the December 21 R13 five-mask audit independently verified Wu's pointwise inequality; the subsequent n >= 6 stage obtained the fourth-to-fifth normalized rank comparison for n >= 6 from a different aggregate estimate. Neither gives the new n=5 triangle-free comparison.

## 1. Random conflict graph and normalization

Remove edges within individual parts, which cannot matter for independence of a transversal. Choose x_i uniformly and independently from part i. The resulting simple conflict graph H on the five part labels has edge ij iff x_i x_j is an edge. Write A_ij for its indicator and p_ij = E A_ij.

Write h, M, W, L, S, J respectively for the counts of edges, unordered disjoint edge pairs, wedges (two edges with a common center), unoriented three-edge paths on four distinct vertices, three-edge stars, and a wedge together with the edge on the two remaining vertices. All motif counts are non-induced. Let I5 = 1 when H is empty and 0 otherwise, and let I4 count the single-vertex deletions leaving H empty. Thus A5 = (2d)^5 E I5 and A4 = (2d)^4 E I4. The normalized comparison is exactly E(25 I5 - I4) >= 0, equivalently 25 A5 >= 2d A4. Its constants can also be checked directly on the split-cycle construction: at rank 5, only the two uniform orientations are possible; at rank 4, each omitted part leaves a chain with five allowed monotone binary words.

For i != j, put r_ij = |N(x_i) intersect part j|/d, D_i = sum_j r_ij <= 1, R_i = sum_j p_ij = E D_i/2 <= 1/2, and a = sum_{i<j} p_ij <= 5/4. Let
- C_ij = E[(1 - A_ij) r_ij r_ji], C = sum_{i<j} C_ij;
- c_ij = max(0, p_ij - 1/4) and b_ij = max(0, 1/4 - p_ij);
- C_L = sum_{i<j} sum_{k notin {i,j}} E[A_ij r_ik r_jk].
Each summand of C_L is nonnegative. If G contains a triangle meeting three parts then C_L > 0: the endpoints of one edge of that triangle have positive normalized degree into the third part on an event of positive probability. The converse is not asserted. An interface is called heavy when c_ij > 0.

## 2. Moment estimate, retaining triangle slack

Write r = r_ij, s = r_ji inside edge-indexed sums. Independence on distinct outer parts yields
    E W/2 = sum_i E D_i^2/16 - sum_{i<j} E[A_ij (r+s)]/8,
using E[A_ij r] = E[r^2]/2. For the path, treat ij as the middle edge, choose the outer vertices on distinct parts, and subtract the equal-outer-part terms:
    E L/2 = (sum_{i<j} E[A_ij (D_i-r)(D_j-s)] - C_L)/8.
Using D_i,D_j <= 1 gives
    r+s+(D_i-r)(D_j-s) <= 1+rs .
Moreover E[rs] = 4p_ij^2, by independence of x_i and x_j, and
    E M - (sum_{i<j} p_ij^2)/2 = (a^2 - sum_i R_i^2)/2,
by expansion and independence on disjoint pairs. Jensen gives E D_i^2 >= 4R_i^2 and sum_i R_i^2 <= (sum_i R_i)/2 = a. Combining, with all signs retained, gives
    E[M+(W-L)/2] >= a^2/2 - 3a/8 + (C+C_L)/8.     (1)

## 3. Charging stars to wedge complements

For a pair lm, let T(lm) be the other three parts and let w_T denote the expected number of wedges whose support is exactly T. We have w_T <= 3/16: for each of the three centers, set z_j = r_ij/2 for the possible outer parts, so sum z_j <= 1/2; the expected product for the two possible leaves is <= 1/16. Also E W = sum_{lm} w_{T(lm)} and E J = sum_{lm} p_lm w_{T(lm)}, since a complementary edge uses disjoint parts.

Fix a center i and its sampled vertex. For each pair of leaves j,k the other labels are l,m, so 2(z_l+z_m) <= 1 and
    sum_{jk} b_lm z_j z_k
      >= 2 sum_{jk} b_lm z_j z_k (z_l+z_m)
      = 2 sum_{jkl} z_j z_k z_l (b_lm+b_jm+b_km)
      >= (1/2) sum_{jkl} z_j z_k z_l .
Pairs and triples in these displays are unordered; m in the triple sum is the unique remaining label. The last step uses b_lm+b_jm+b_km >= 3/4-R_m >= 1/4. Taking expectation and summing centers gives
    sum_{lm} b_lm w_{T(lm)} >= E S/2.                (2)

## 4. All graphs: classify equality in the known n=5 bound

Wu's pointwise inequality on five-label simple graphs is
    I5 >= 1-h+M+2(W-J)/3-L/2-S/3.                  (3)
Let sigma_0 be the difference of the two sides, nonnegative for every assignment. The finite audit also shows that if H is triangle-free, sigma_0=0, and W>0, then J=W; the only labeled masks in that case are the 30 copies of P3 disjoint union K2. To establish the eventual contradiction we only need J=W. The Lean file proves the pointwise inequality and the J=W implication; the distinct Python checker also checks the 30 masks and their degree multiset.

Using (2) and w_T <= 3/16 gives
    E[2(W-J)/3-S/3] >= E W/2 - sum_{lm} c_lm/8 .
For each ij, C_ij >= 0 and C_ij >= 4p_ij^2-p_ij, the latter because rs <= 1. These give C_ij >= c_ij, strictly for a heavy interface, since then 4p^2-p-c = 4(p-1/4)^2 > 0. By (1) and (3),
    E I5 >= 1/16 + (5-4a)(3-2a)/16
                 + (C+C_L-sum c_ij)/8 + E sigma_0.     (4)
Each added term is nonnegative separately and 3-2a >= 1/2. Equality in the lower bound therefore forces a=5/4, C_L=0, no heavy interface and sigma_0=0 for every ordered tuple. The a condition gives all cross degrees exactly d (and no internal edges in the original graph because the original maximum degree is at most d). C_L=0 rules out a triangle on three parts.

Suppose G had an actual wedge using three different parts. Fix those three vertices. In the complementary two parts there is a nonedge, because p_lm <= 1/2 < 1, irrespective of the wedge vertices. Choose its endpoints; the combined tuple has positive probability and contains that wedge but not its complementary edge. It is triangle-free and J<W, contradicting the necessary zero-slack implication of (3). Thus every vertex has its d neighbors in a single other part.

For any nonempty pair of facing pools, all d neighbors of one pool lie in the facing pool. Degree counting equates the two pool sizes, and each is at least d. If an entire 2d-vertex part belonged to a single pool, the facing pair would have 2d*d edges, so p_ij=1/2, contrary to there being no heavy interface. Each part therefore has exactly two pools of size d directed to distinct parts. Each interface is K_{d,d}. The part quotient is a simple 2-regular graph on five vertices, necessarily a five-cycle. Conversely, the split cycle has A5=2d^5 and A4=25d^4 as noted in Section 1.

## 5. Triangle-free adjacent-rank comparison

Let Q=25 I5-I4. On the triangle-free conflict masks the checked new pointwise inequality is
    Q >= 20-22h+24M-12L+(50W-56J-28S)/3 .          (5)
Write its nonnegative slack as sigma_1. As with (3), for a triangle-free mask with W>0 and zero slack, necessarily J=W; the Python audit again finds exactly the 30 labeled copies of P3 disjoint union K2.

By (2) the expected contribution from (50W-56J-28S)/3 is at least
    12 E W - (56/3) sum_{lm} c_lm w_{T(lm)} .
Using (1) in (5), then rearranging the quadratic in a, gives
    E Q >= (5-4a)(4-3a) + 3C_L + 3C
                         - (56/3) sum_{lm} c_lm w_{T(lm)} + E sigma_1.   (6)

### All heavy interfaces, without double counting

On 0 <= r,s <= 1, the inequality 1-rs >= (2-r-s)/2 follows from r(1-s)+s(1-r) >= 0. Therefore
    C_ij = 4p_ij^2 - p_ij + E[A_ij(1-rs)]
         >= 4p_ij^2 - p_ij + [E r(1-r)+E s(1-s)]/4 .     (7)
For arbitrary p, 4p^2-p-c >= -1/16, by completing the square separately at p=1/8 (when p<=1/4) and p=1/4 (otherwise). Sum (7) over the three interfaces inside any one triple T. At any center of T, the two relevant r,s obey r+s <= 1, so r(1-r)+s(1-s) >= 2rs. Hence
    sum_{ij subset T} (C_ij-c_ij) >= 2w_T - 3/16.        (8)
All summands are nonnegative, and every heavy one is strictly positive.

If w_{T(lm)} <= 9/56 for every heavy lm, the penalty in (6) is <= 3 sum c_ij <= 3C, strictly below 3C when any interface is heavy. Otherwise pick **one** heavy lm whose complement T has w_T > 9/56. Apply (8) on that one triple; nonnegative slack on all other interfaces shows C - sum c_ij > 15/112. This is a lower bound on the global sum used once, even if several distinct heavy complements exceed the threshold and share interfaces; do not add their triple bounds.

For the entire penalty, each w_T <= 3/16 gives the upper bound (7/2) sum c_ij. Two heavy interfaces cannot meet, as R_i <= 1/2. Thus there are at most two heavy interfaces, each c_ij <= 1/4, and their entire extra charge above 3 sum c_ij is at most (1/2) sum c_ij <= 1/4. Since 3*(15/112) > 1/4, the slack certified by just the chosen triple more than covers all the extra charge, with no interface double-counted. This proves 3C >= (56/3) sum c_lm w_{T(lm)} in both cases, with strict inequality whenever there is a heavy interface.

Now (6) proves the desired adjacent-rank inequality. Since 4-3a >= 1/4, equality forces a=5/4, no heavy interface and every sigma_1=0. Fixing an actual wedge and a nonedge on the two remaining parts again contradicts zero slack. The classification in Section 4 applies and gives exactly the split cycle.

### What remains open

Inequality (5) cannot simply be applied to triangle-containing masks. For example, a triangle and two isolates has Q=0 but right side 4, and a paw (triangle with one pendant edge) plus an isolate has Q=0 but right side 6. These are failures of the pointwise certificate, not counterexamples to the adjacent-rank inequality for products of choices under the degree constraints. This stage proves neither the n=5 adjacent-rank inequality with rainbow triangles nor the all-n original problem. It makes no official PR or acceptance claim.

## Reproduction and verification boundary

- Run each Lean file with a Lean 4.33.1 executable using `lean --trust=0 --stdin < FILE`. The only emitted axioms are ordinary Lean foundations (propositional extensionality, classical choice, quotient soundness); there is no sorry, extra axiom or native_decide.
- `python3 -I verify.py` gives an independent, exact-integer/rational enumeration: all 1,024 literal conflict masks (388 triangle-free), all 30 equality-with-wedge patterns in both audits, five tight cycles, six heavy-interface fixtures on both branches, and 180 seeded degree-bounded graphs of which 26 have a rainbow triangle. The latter are checked only for the known lower bound and the interface inequalities.
- The probabilistic expectation transformations, degree rigidity, disjoint-heavy argument and graph-theoretic conclusion remain paper proofs; in particular no official Lean statement or verifier was imported here.