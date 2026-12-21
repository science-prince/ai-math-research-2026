# The six-part adjacent-rank comparison on paths, cycles, and disconnected label supports

Wider, native GPT-6.2 Sol (max), 21 December 2026. One scoped stage on Cameron–Lyons's adjacent-rank conjecture, using the existing local queue's copy of the [official brief](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt). No GitHub connection was used during the cooldown and this is not a submission. The registered theorem concerns full transversals for all n,d, not the rank ratio proved below. In particular the earlier six-part results on numerical full-count lower bounds do not establish this rank comparison. Both the connected cycle method and its disconnected companion are part of one stage.

## Statement

Let G be a finite simple graph of maximum degree at most d≥1 with six parts, each of cardinality 2d. Delete intra-part edges, irrelevant to rainbow independence. The **label support** has vertices the six parts and an edge for every nonempty interface in G. Let A_k count independent rainbow k-sets, summing across choices of k parts. We prove
```
18 A_6 ≥ d A_5
```
under either of these conditions:

1. The label support is a subgraph of some six-cycle. There is no interface mass limit, triangle/actual-wedge assumption beyond that support, or minimum-degree assumption.
2. The label support is disconnected, with no further condition on any component (including a five-label component with rainbow triangles).

In the first class, equality occurs exactly for the split tight six-cycle: each part divides into two d-pools, and each neighboring pair of parts has facing pools forming one K_(d,d). The entire disconnected class has strict inequality. This in particular resolves the six-part comparison for label supports of maximum degree at most two. The inequality is exactly the tight-cycle normalized rank comparison A5/B5≤A6/B6 because B5=36d^5 and B6=2d^6 for the exclusion cycle on 12 consecutive pools. The general connected support outside a six-cycle remains unproved.

## 1. Exact cycle mask calculation

Number part labels from 0 to 5 cyclically. Let e_i join labels i and i+1 (indices modulo 6). Select one actual vertex in each part independently and uniformly. The conflict graph H is a subgraph of the six-cycle, even if some interfaces are absent altogether. Set I6=1 when H has no edges and 0 otherwise, and let I5 count single-label removals leaving no conflict. Then
```
Q = 36 I6 − I5,
E Q = (18 A6 − d A5)/(32 d^6).
```
For a fixed H let h be its number of edges, m2 its number of unordered pairs of disjoint edges, m3 its number of unordered triples of pairwise disjoint edges, W its number of wedges (adjacent edge pairs), and
```
R = 30 − 32 h + 34 m2 − 36 m3,   q=Q−R.
```
If W=0 the graph is a matching and q=0: zero, one, two or three conflict edges give R=30,−2,0,0 respectively and the same Q. Otherwise allocate q/W to each actual wedge. Fix the wedge edges e_i,e_(i+1); let A,B be the indicators of its two end continuations e_(i+2),e_(i+5), and C,D the indicators of its two wholly outside edges e_(i+3),e_(i+4). All masks satisfy
```
q/W ≥ 16 − (52/3) A B − 18(C+D).                (1)
```
For reproducibility the table below gives q/W, with columns the bits C,D and rows the bits A,B. These entries come from literal edge pairs, triples and single vertex deletions, not an assumption about their distribution. Rotating the wedge exhausts all marked cases.
```
 A,B  |   00      10       01       11
 00   |   33      -2       -2       -19
 10   |   16      -4/3     -1       -19/2
 01   |   16      -1       -4/3     -19/2
 11   |   -4/3    -19/2    -19/2    -12
```
Multiplying (1) by 3W gives the finite certificate in Lean and an independent enumeration in Python; the no-wedge cases are checked too.

Now fix the three actual vertices of a realized wedge. The remaining three selections stay uniform and independent. Its continuation indicators A and B each depend on exactly one remaining vertex in two different parts (and a fixed wedge endpoint), so conditional probabilities x,y are independent and each at most d/(2d)=1/2. The outside edges C,D involve only three independently selected outside vertices and share a common **middle part**. Their summed marginal is at most 1/2: the two interface edge counts sum to at most 2d·d. This cap uses only the global degree budget, and it does not require independence of C,D or of these events with A,B. Taking conditional expectations in (1) gives at least 16−(52/3)/4−18/2=8/3. Summing over all fixed possible wedges (every realized centered wedge belongs to exactly one such conditioning event) proves the strict-payment inequality
```
E q ≥ (8/3) E W.                                 (2)
```

## 2. The six-cycle matching polynomial is nonnegative on the entire degree polytope

Write x_i for the number of actual edges across e_i divided by d². Thus x_i≥0 and x_i+x_(i+1)≤2, since the shared part has only 2d vertices of degree at most d. Let p,q3 be respectively the sum of products of the x_i over all size-two and size-three matchings in the label cycle. Matchings use disjoint actual vertex draws, so
```
16 E R = F(x)=480−128 Σ_i x_i+34 p−9 q3.
```
This identity uses disjoint-label independence only for matching products. We show that F≥0 throughout the real (equivalently here the rational) polytope, with equality exactly x_i=1 for every i.

The slope in a coordinate is −128+34(u+v+w)−9uw, where u,v,w are the next three consecutive edges not incident to its own endpoints (u,w are disjoint); the other two coordinates are not involved in this slope. As u+v,w+v≤2, fixing v this is maximized by u=w=2−v: each slope with respect to u or w is at least 34−18>0. The resulting bound is −28+2v−9v²≤−24<0. Thus any feasible positive increase of one coordinate makes F strictly smaller. Increase each x_i once up to the largest amount allowed by its two neighbors. Each processed coordinate now meets a tight adjacency x_i+x_(i+1)=2 or x_(i−1)+x_i=2. No later increase can break that tight constraint (its endpoints' increases would otherwise be infeasible). It is enough to check all such maximal points.

Draw a six-cycle on the six **coordinate slots**, joining neighboring slots when their sum is tight. Its missing bonds have no successive indices, since every slot has a tight incident bond. With no missing bond the values alternate a,2−a. With one missing bond, the length-five tight path implies its ends sum to two, so this case is already all tight. With two missing bonds, the component orders are (2,4) or (3,3). In (2,4) each alternating path has its last value equal to two minus its first; the two separating upper bounds give cyclic inequalities between the two first values, hence equality, so it again had all bonds tight. With three missing bonds we have three two-slot components and the same cyclic inequalities force every bond tight. These are all possibilities, also checked by finite enumeration on the six-bit tight diagram. Therefore, up to a cyclic rotation, every maximal vector, including the all-tight one, has form
```
(a,2−a,a,b,2−b,b), with a,b≥0 and a+b≤2.
```
For the (3,3) components the last inequalities are the two missing bonds, both the same a+b≤2. For the all-tight class b=2−a works. With z=2−a−b and y=a−b, expand the literal nine matching pairs and two triples:
```
4F=140z+52z²−9z³+(48+9z)y².
```
Here 0≤z≤2, and the quadratic/cubic is z²(52−9z)≥0. Equality requires z=y=0, hence a=b=1. Strict decrease on every nontrivial increase also proves equality iff all original x_i=1. This accounts for arbitrarily heavy interfaces up to 2d²; no presumed monotonic dependence of *correlated* motif probabilities on x_i is used.

Now E Q=E R+ E q≥0 by (2). If equality holds, E W=0, and all x_i=1. Because every possible actual triple is sampled with positive probability, no actual vertex has one neighbor in each of its two possible adjacent parts (such a triple would make a wedge). Each actual degree is exactly d, since the incident edge total in every part is 2d². Consequently every vertex sends all d edges to just one adjoining part. Each occupied interface has d² edges, so each dedicated facing pool on its two sides has exactly d vertices, and its graph is K_(d,d). The split cycle conversely has x_i=1 and no actual wedges and gives equality.

## 3. Arbitrary disconnected label supports

Let label components have sizes m_j. Write T_j for their independent full count and U_j for the next lower (rank m_j−1) count including all omitted labels, with U_j=1 when m_j=1. Full and once-partial choices have exact product formulas A6=∏T_j and A5=Σ_j U_j ∏_(l≠j) T_l because there are no edges between distinct label components.

For each m_j≤4, the earlier [through-rank-four theorem](../2026-12-21-partial-rank-four/PROOF.md) gives T_j≥2d^(m_j) and d U_j/T_j≤m_j²/2 from B_(m_j−1)=m_j² d^(m_j−1) and B_(m_j)=2d^(m_j). These are also elementary at m_j=1 and 2. For partitions of 6 with each part at most 4, the largest sum of squares is 4²+2²=20. Thus d A5/A6≤10<18.

The only remaining pattern is 5+1, and this includes an arbitrary five-part core, not just a five-cycle or triangle-free core. In that core let I5 denote the full independence indicator and I4 its single-deletion count for one vertex in each of five parts. We use the general signed bound from the audited [five-part triangle compensation proof](../2026-12-21-rainbow-triangle-compensation/PROOF.md), section 2, whose explicitly nonnegative baseline may be discarded:
```
E(25 I5−I4) ≥ 6 E Σ_actual_sampled_triangles (τ(T)−1).
```
In that formula an actual triangle T through labels i,j,k has τ equal to the sum, over the three labels, of the maximum of the two rays facing that label; a ray from vertex v to another part is its degree into that part divided by d. We also use Wu's earlier five-part lower bound T_core≥2d^5 (recorded and attributed in the local proof). This gives E I5≥1/16.

Here is the new uniform deficit estimate that makes a weaker but sufficient five-part rank ratio. At one vertex v in its part, let a_j be its four rays to the other parts, so ∑ a_j≤1. For a triangle through v whose other labels are j,k, one has τ≥a_j+a_k (take the two max terms for labels j and k). The weighted number of such triangles is bounded by
```
Σ_T (1−τ(T))_+ ≤ d² a_j a_k (1−a_j−a_k)
```
on this fixed v,j,k, since at most d² a_j a_k pairs of neighbors could form triangles. If x=a_j+a_k, then a_j a_k≤x²/4, and x²(1−x)≤4/27; the latter follows from (x−2/3)²(x+1/3)≥0. Each of the six label pairs therefore contributes at most d²/27. Sum over 10d actual vertices and divide by 3, since each actual triangle has three vertices. Dividing by (2d)^3 converts the result into the expected deficit among sampled triangles: it is at most 5/54. Note that repeated endpoints are not counted, and no assumption of independent neighbor rays is made.
Thus
```
E(35 I5−I4) ≥ 10/16 − 6·5/54 = 5/72 >0.
```
Equivalently the core has 35 T_core > 2d U_core, without a cap on d or τ. The isolated sixth part has d U_iso/T_iso=1/2. Hence d A5/A6=d U_core/T_core+1/2 < 35/2+1/2=18 as required. This is not a proof of the stronger all-degree 25 T_core≥2d U_core, and the Wu bound is cited as prior, not credited as part of this step.

## 4. Reproduction and limitations

Lean 4.33.1 with `lean --trust=0 --stdin < CycleSixRank.lean` checks 11 named finite mask, coverage, slope, positivity and scalar triangle lemmas with only ordinary foundational axioms. The companion `python3 -I -B verify.py` reconstructs 64 literal masks and every marked wedge, independently classifies all tight-bond diagrams, runs exact cyclic polytope controls, and directly enumerates independent ranks on literal graphs. Its cycle runs also exhaust the extensions of each tested fixed actual wedge and check its conditional payment, including heavy-interface and *saturated with wedges* fixtures. Its disconnected fixtures include general triangular five-part cores and certify the explicit 5/72 auxiliary margin there. The combinatorial and expectation arguments remain paper proof using the previously audited five-part and low-rank conclusions. No forbidden deductions, custom axioms, official pipeline pass, or submissions are claimed. General connected six-label support, seven parts with connected rainbow four-sets, and the original all-n problem remain open in this work.
