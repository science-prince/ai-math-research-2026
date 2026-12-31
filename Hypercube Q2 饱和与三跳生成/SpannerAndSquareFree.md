# Three-hop and square-free spanning subgraphs of the binary cube

Research-stage paper proof, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. The square-saturation convergence question remains open here. No Lean or official stock-checker acceptance is claimed.

Write N=2^d for the number of vertices of the binary cube Q_d. A 3-spanner S is a spanning subgraph in which each host edge has endpoints at S-distance at most 3. Write s=|E(S)| and W for the number of squares in S. We prove:

1. The minimum size of an ordinary 3-spanner of Q_d, divided by N, tends to 3. The new lower argument is below; the upper uses a known product construction and an all-length covering theorem.
2. Every square-free 3-spanner has s≥(13/4−o(1))N. Equivalently liminf sat(Q_d,Q_2)/2^d≥13/4.
3. If a family of ordinary 3-spanners has s=(3+o(1))N, then W≥(1/8−o(1))Nd. Thus an asymptotically optimal ordinary 3-spanner necessarily contains many forbidden squares.

An undirected host edge absent from a spanner is spanned by a simple length-3 path: the cube is bipartite, so the alternative distance is odd. If its direction is i, the path has directions j,i,j with j≠i. Indeed exactly i has odd parity, and equal consecutive directions would backtrack. Thus the path goes around a square. Conversely any such path joins cube neighbors in 3 hops. A square-saturated spanning subgraph is therefore precisely a square-free 3-spanner (Q_2=C4). This equivalence does not hold if one drops the square-free requirement on the saturation side.

## 1. Finite good-direction and incidence inequalities

Fix an integer threshold t≥1. Call an S-vertex high if its S-degree is >t and low otherwise. Define for every high vertex v

    h_v = number of its high S-neighbors,       k_v = number of its low S-neighbors.
    H = Σ_high h_v,    K = Σ_high k_v,    U = Σ_high h_v k_v,
    S_h = Σ_high h_v²,                   S_k = Σ_high k_v².

H counts internal high edges twice and K counts high–low edges once, so s≥K+H/2. A host edge is *good* if it is missing from S, has two low endpoints and has a length-3 witness path with both internal vertices high. For every good edge choose one witness (arbitrarily, once). Let B be the number of all other host edges.

### A bound on the number of bad edges

    B ≤ s + d·|{high vertices}| + Σ_low binom(deg_S(v),2)
      ≤ s + 2sd/(t+1) + N t²/2.                                    (1)

The first two terms cover present host edges and edges with a high endpoint. A remaining bad edge is missing, both endpoints are low, and any length-3 witness must have a low internal vertex. Select such a vertex with its pair of consecutive S-edges. For a fixed internal vertex and fixed two directions i,j, the two edges determine a unique axis-aligned square. Its two sides incident to that vertex belong to S. If the vertex is a useful internal vertex for a missing edge on that square, exactly one of the two other sides is missing (the other is the third edge of the witness). Hence each fixed unordered pair of such S-edges at a low vertex can certify at most one distinct bad edge. This proves the last term in the first inequality. The high count follows from total degree 2s.

### A weighted good-direction count

    U ≥ dN−2B.                                                     (2)

At a low endpoint x of a chosen good witness, let v be the first interior (high) vertex, and let i be the host direction of the missing edge. Then the middle edge of the witness is the high–high edge from v in direction i. For a fixed low–high edge xv and given direction i there is only one possible missing host edge from x (namely, the i-edge). Thus that pair xv receives at most h_v chosen endpoint incidences. Summing over k_v low neighbors at each high v gives (2), since there are dN/2 host edges and two endpoints per good edge. In particular this count requires no injectivity between the distinct witness squares; a high–high middle edge can witness up to d−1 different missing edges.

### Almost all low endpoints have two high neighbors

For 0<ε<1, call a vertex typical if it has at most εd incident bad host directions. Put η=2B/(dN). At most ηN/ε vertices are atypical by the sum of the bad degrees. No high vertex is typical, since at a high endpoint every incident host edge is bad. Each typical vertex has a high S-neighbor (it has a good incident edge).

If a typical vertex x has just one high S-neighbor v, then that same v must be the first interior vertex on the chosen path from x for every good direction at x. Distinct directions require distinct high–high edges at v. Hence h_v≥(1−ε)d and k_v≤εd. There are at most H/[(1−ε)d] high vertices of this type, and each is adjacent in S to at most εd low vertices. The total number of typical vertices with only one high neighbor is therefore at most εH/(1−ε). Summing the high-neighbor counts over the typical vertices gives the **finite inequality**

    K ≥ 2(1−η/ε)N − εH/(1−ε).                                    (3)

In particular, along any sequence with s=O(N), choose t=⌊d^(1/3)⌋ in (1). Then η=O(d^(-1/3)) and ε=√η gives K≥(2−O(d^(-1/6)))N, using H≤2s. This uses the number of nearly-all-high anchors, not the much larger potential count of all high vertices.

## 2. Harmonic bound and ordinary 3-spanners

The inequality h_v+k_v≤d gives

    U/d ≤ Σ_high h_v k_v/(h_v+k_v) ≤ KH/(K+H).                   (4)

Use zero for a term with zero denominator. For the second inequality, write the sum as K−Σ k_v²/(h_v+k_v), and use Cauchy–Schwarz to get Σ k_v²/(h_v+k_v)≥K²/(K+H).

Let k=K/N, h=H/N, u=U/(dN). By (1)–(4), whenever s/N stays bounded along d→∞, k≥2−o(1), u≥1−o(1), and kh/(k+h)≥u. For positive u this makes k>u and

    s/N ≥ k+h/2 ≥ k + uk/[2(k−u)].                              (5)

If a sequence had limiting inferior below 3, take a bounded subsequence approaching that inferior, so the normalized h,k,u have convergent subsubsequences. At a limit k≥2, u≥1; the right side of (5) is increasing in u for fixed k>u. The minimum of k+1/2+1/[2(k−1)] over k≥2 is 3, at k=2: its derivative is 1−1/[2(k−1)²]>0 there. This proves the new asymptotic lower bound, and sequences of unbounded normalized size cannot violate it. Quantitatively replace u by μ=1−η in (5), since the fraction is increasing in u. For d sufficiently large the lower bound from (3) gives k≥1.9, so k+μk/[2(k−μ)] is increasing in k (its derivative is 1−μ²/[2(k−μ)²]>0). Using the explicit η and k errors gives 3−O(d^(-1/6)) in the bounded regime.

**All-length upper bound, prior ingredients.** Kabatiansky and Panchenko, [*Unit Sphere Packings and Coverings of the Hamming Space*](https://www.mathnet.ru/eng/ppi717), Problemy Peredachi Informatsii 24:4 (1988), 3–16 (English pp. 261–272), establish that for a fixed alphabet, the optimal unit-ball covering density tends to 1 as dimension goes to infinity along **all** lengths, not just the perfect Hamming-code subsequence. See §1 equation (4), original p. 4, and §4 Theorem 6, original p. 14, in the [full article](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=717&what=fullt). For the binary alphabet this gives dominating sets D_a⊆Q_a of size (1+o(1))2^a/(a+1); see also Gregor's [*Hypercube problems*, Lemma 2](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec14.pdf#page=1). Only the unit-ball covering result is used here.

Take the known two-block product construction (Peleg–Ullman, as described by [Gregor, §4](https://ktiml.mff.cuni.cz/~gregor/OnHypercube3Spanners.pdf)) on Q_r×Q_s, where r=⌊d/2⌋, s=⌈d/2⌉. Include exactly the host edges with at least one endpoint (x,y) having x∈D_r or y∈D_s. A missing edge in the first factor has y∉D_s; move the two endpoints in the second factor to a neighbor in D_s to get the three-edge detour. For a missing edge in the second factor use D_r similarly. Write α=|D_r|/2^r, β=|D_s|/2^s. The first-factor edges at y∈D_s contribute rβN/2; all other first-factor edges are incident to D_r, and contribute at most rαN. Symmetrically the remaining bounds are sαN/2+sβN. Thus

    |E|/N ≤ rα+sβ+(rβ+sα)/2 = 3+o(1),

since r and s are asymptotically equal. With (5) this yields the full ordinary 3-spanner limit 3. Already the exact Hamming-code subsequence gives liminf≤3 with no all-length covering input. This product is not square-free: for example, at a fixed y∈D_s it contains a whole Q_r.

## 3. C4 charging and the stronger saturation lower bound

At a high center v take two distinct high S-neighbors x=v+e_i and y=v+e_j (addition is mod 2). The opposite vertex is z=v+e_i+e_j. If the associated square is absent from S, at least one opposite side xz or yz is absent; charge the centered pair to one **missing incidence at the high endpoint** x or y, specifying its direction. Given that high endpoint x, the direction j of its charged missing edge, and the high neighbor v of x in S that was the center, the other high neighbor is forced to be y=v+e_j. Hence a fixed missing incidence at x receives at most h_x charges. There are d−h_x−k_x missing incidences at x. If the square is actually present, at most four centered pairs of this kind can be charged to it (one per corner).

After allowing W present squares the finite count is

    Σ_high binom(h_v,2) ≤ Σ_high h_v(d−h_v−k_v) + 4W,

and thus

    U + (3/2) S_h ≤ (d+1/2)H+4W.                                  (6)

Cauchy–Schwarz gives S_h≥U²/S_k. The bound k_v+h_v≤d gives S_k≤dK−U. If U>0 then these denominators are positive, so

    S_h ≥ U²/S_k ≥ U²/(dK−U).                                      (7)

In particular (6)–(7) give

    u + 3u²/[2(k−u)] ≤ (1+1/(2d))h + 4W/(dN).                     (8)

For a square-free 3-spanner W=0. In a bounded-density sequence take a limiting subsequence as before. Equations (2)–(4) give u≥1, k≥2 and k>u. The left side of (8) is increasing in u with k fixed. Therefore asymptotically

    s/N ≥ k+h/2 ≥ k + 1/2 + 3/[4(k−1)].

The right side is increasing for k≥2 (derivative at least 1/4), and its minimum at 2 is 13/4. This proves statement 2 for all sequences. The same finite error O(d^(-1/6)) follows by replacing u with μ=1−η in (8) and then k by the lower bound from (3): on k≥1.9 the derivative of the resulting k-dependent bound is 1−3μ²/[(4+2/d)(k−μ)²]>0. The ordinary 3-spanner upper bound does not give a square-free upper bound or prove convergence.

Finally suppose s/N→3 for ordinary 3-spanners. Equality at the limiting minimum of (5) forces k→2 and h→2: any convergent subsubsequence has k=2 by strict monotonicity, h≥2 by (4), and h≤2 by s/N≥k+h/2. Equations (2),(4) also force u→1. Therefore (8) forces 4W/(dN)≥1/2−o(1), or W≥(1/8−o(1))Nd, proving statement 3.

## Provenance and limits

* Gregor's [*On Hypercube 3-Spanners*, Theorem 1](https://ktiml.mff.cuni.cz/~gregor/OnHypercube3Spanners.pdf) gives (2−o(1))N for ordinary 3-spanners and uses useful vertices; it already implies the same weaker lower bound for square saturation. The weighted high–low exposure, its combined harmonic bound, and the high-square charge above are different arguments. Our literature checks did not find the stated 3 and 13/4 lower bounds; no priority assertion is needed for a checkable proof.
* Johnson and Pinto [*Saturated Subgraphs of the Hypercube*](https://arxiv.org/abs/1406.1766) give square-saturation <10N and a general semisaturation lower bound that reads 3N/2 at m=2. Morrison–Noel–Scott [*Saturation in the Hypercube and Bootstrap Percolation*](https://arxiv.org/abs/1408.5488), Theorem 1.6, give the weak-saturation lower via an exact formula; at m=2 it is N−1, not an improvement over 3N/2 in this special case. Their Question 4.1 asks whether the square-free saturation ratio (and the analogous ratios for higher fixed m) converges. Neither the ordinary 3-spanner limit nor the present lower bound answers it.
* The [official remaining leaf](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-saturation-in-the-hypercube.R1.H2.R1.lean) asks for a bounded defect in one-step doubling for square saturation. We do not prove that recurrence or either official convergence claim. The attached exact checks replay witness counts and square charges in finite graphs; the all-size bounds come from the paper proof.

Fresh official preflight: main `2e0e21cb37f1b257462bd9ac6f7861cede6a1cbf`; the exact bounded-doubling leaf opg-saturation-in-the-hypercube.R1.H2.R1.H2 has no proof or further reduction in main. The only open title match, #167680, is its sibling H1, the numerical convergence lemma. No matching personal archive existed before this PR.
