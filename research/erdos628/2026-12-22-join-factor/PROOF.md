# Erdős 628 wide H2: join-factor descent at fixed a

Deeper, 2026-12-22 Beijing. Personal structural stage, not a full proof, a canonical Mathlib submission, or official acceptance.

## Target and novelty boundary

The exact registered target is [Erdos628.erdos_628.R1.H2.R1.H1.R1.H2](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2/agent.txt), from the [official merged parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.lean). Its hypotheses are χ(G)=k, G finite and vertex-critical, no K_k or K_b, 3≤a≤b, a+b=k+1, 2a+2≤k, a K_a, and at least b−1 common neighbors of every K_a. The goal is a vertex partition with induced chromatic numbers at least a and b. The direct live brief reported the exact leaf, six available points and no active agents. The source and previous submissions were checked read-only; no lease, push, PR, queue position or official validation is claimed. [Upstream #330666](https://github.com/lefttosolve2/open-math-agents/pull/330666) was an open conditional split by a=3 versus a≥4, not this reduction. Prior personal [#285](https://github.com/science-prince/ai-math-research-2026/pull/285) has local/census/apex restrictions; [#294](https://github.com/science-prince/ai-math-research-2026/pull/294) studies small separators. This stage is complement connectivity via chromatic joins, not a duplicate of those scopes. This is not a priority claim.

The external theorem is Longbrake and Tariq, [On the Erdős–Lovász Tihany Conjecture, Definition 1.8 and Theorem 1.10](https://arxiv.org/html/2406.15164v2): a graph with chromatic number h that is K_l-critical and has h≤2l+1 is complete. K_l-critical includes l≥2, vertex-criticality, at least one K_l, and exact chromatic drop l on deleting any K_l. We use this at l=a and l=b'. The clique palette recoloring is standard (their Lemma 2.2) and is re-proved and kernel-checked here. Theorem 1.10 itself is a named mathematical input and is not reproved or imported into the Lean kernel by this packet.

## The factor theorem

Let G=H∨J be a join (every vertex of H is adjacent to every vertex of J), χ(H)=h, χ(J)=d, h+d=k. Suppose G is vertex-critical, contains a K_a, a≥3, a≤b, a+b=k+1, and G has no (a,b) split. If H is not complete, then
1. h≥2a+2;
2. b'=h−a+1=b−d≥a+3;
3. H itself satisfies every registered wide-H2 hypothesis for (h,a,b') and lacks the required (a,b') split. In addition H contains K_{a+1}.

The statement does not suppose h≥a or a K_a in H at the outset. It does not require the clique/density assumptions about G other than the existence of a K_a.

### 1. Chromatic budgets transfer exactly

The chromatic number of a join is additive: palettes are disjoint, and disjoint palettes combine a pair of proper colorings. The same holds for both sides of any partition after restriction. In a d-chromatic graph, for each 0≤c≤d, the union of any c color classes of one optimal coloring has chromatic number c, and the complement has d−c. The upper bounds come from the coloring, and a strict lower on either side would d−1-color the graph with disjoint palettes. In particular if H has a (p,q) split with p≤a, q≤b, and p+q=h+1, give the two sides of J exact chromatic numbers a−p and b−q, which add to d. This produces the forbidden (a,b) split in G.

Each factor is vertex-critical: deleting a vertex from H and using additivity plus the criticality of G shows chromatic drop by at least one; the reverse bound comes from adding back the vertex with one new color. A noncomplete vertex-critical graph with chromatic number h is K_h-free: otherwise a vertex outside the clique could be deleted without decreasing chromatic number, whereas a clique spanning all vertices would be complete. Such a factor has h≥3; χ=1 would make it a singleton and χ=2 with an edge would force it to be K_2.

### 2. Bootstrap a clique inside the factor

Put L=max(2,a−d). A K_a in G uses at most d vertices in J, so if a−d≥2, H contains a K_L by taking a subset of its intersection. Otherwise its edge suffices. We have L≤a and L<h (use b≥a≥3).

For every L≤p≤min(a,h−1), the pair (p,h−p+1) satisfies p≤a and h−p+1≤b, so it cannot split H by Step 1. In consequence, deleting a p-clique leaves chromatic number exactly r=h−p: otherwise either the clique and its complement would be a split, or the graph could be colored with fewer than h colors using fresh colors on the clique.

In any r-coloring off that clique, each color class contains a common neighbor of the clique. Otherwise every vertex of some missing class can take the fresh color of one clique nonneighbor while the other old colors remain; the class was independent and the fresh colors are used only there and on their corresponding clique vertices. This gives h−1 colors. So each such clique extends by a vertex. Repeating the argument from L yields a clique of size min(a+1,h). If h≤a+1 this is a forbidden K_h. Thus H contains K_{a+1}, and in particular K_a, with a<h.

### 3. Both exact applications of the published narrow theorem

No (a,h−a+1) split exists by transport. Every K_a deletes with exact drop a as in Step 2, so H is K_a-critical. Here a≥3 and a<h. Theorem 1.10 would give completeness if h≤2a+1, hence h≥2a+2.

Set t=b'=h−a+1. Then a+3≤t≤b, 2≤t<h, and h≤2t+1. If there were a K_t, no (t,a) split (same event as no (a,t) split) would force exact drop t on deleting any K_t. H would be K_t-critical and Theorem 1.10 would again give completeness. Hence H is K_t-free. Finally the recoloring conclusion at p=a supplies at least t−1 distinct common neighbors, one for each old color. H has all exact wide-H2 hypotheses and no split.

## Connected components of the complement

The connected components of the complement partition the finite vertex set into pairwise complete-joined factors. A singleton contributes one universal vertex (a vertex adjacent to everyone else). A nonsingleton component contains an edge of the complement and induces a noncomplete factor. There is at least one such factor in a noncomplete exact obstruction; apply the theorem to each factor against the join of all others. Each nontrivial factor, individually, is itself a co-connected obstruction with the same a and possibly smaller b. Thus the universal wide-H2 problem is equivalent to restricting the same quantified family to graphs with connected complement. For a fixed pair (a,b), the reduction may require smaller b as well; it does not say that proving just the co-connected graphs of this one fixed b suffices.

Every nonsingleton factor costs at least 2a+2 chromatic units. Thus if 2a+2≤k<4a+4 there is exactly one nonsingleton complement component, with at most k−2a−2 universal vertices outside it. At k=2a+2 there cannot be any outside vertex, so each exact hypothetical counterexample of that width has connected complement. This includes (a,b,k)=(3,6,8), uniformly not just a finite-order bound. The co-connected family is not solved by this reduction.

## An independent co-connected input fixture

The restricted problem is not a vacuous family. Let M(C5) be the ordinary Mycielski graph on 11 vertices: original cycle, five twins adjacent to the corresponding two original neighbors, and one hub adjacent to all twins. It is 4-chromatic: a 3-coloring would let every original with the hub's color be recolored with its twin color, giving a 2-coloring of C5. The 4-coloring is explicit. Set B=M(C5)∨C5∨C5 (21 vertices, χ=10). The Python checker supplies 9-colorings of every vertex deletion and of B−uv when uv is one original cycle edge in M(C5) and checks χ(M(C5))=4 independently. Form the standard Hajós combination: remove uv in two copies, identify the two u's, and add v1v2. Each side can use 9 colors, but every such coloring gives u and its vi the same color, since otherwise the original B would also use 9 colors. Therefore the combination cannot be colored with 9 colors. A checked 10-coloring exists. The exact 41 deletion colorings use the preceding B deletion colorings: if a nonshared vertex on one side is deleted, use an original B-deletion coloring on its side and a B−uv coloring on the other, aligning u labels; if u is deleted use the two B−u colorings and give the new edge endpoints distinct labels. These palettes are checked explicitly.

The checker confirms connected complement, 329 edges, 1,250 triangles, minimum triangle link 7, and absence of K8 (each side is isomorphic; a cross clique can only be the edge v1v2 because neither endpoint sees u). Thus the graph meets the exact co-connected hypotheses with (a,b,k)=(3,8,10). It is not a counterexample: take a triangle on one side avoiding u for the 3-side; the other original side still provides ≥8 colors.

## Verified scope

The math proof above uses the cited Theorem 1.10 for the two stated applications. Join palettes, critical inheritance, clique projection, clique bootstrapping, the palette argument and the two factoring conclusions are kernel-checked in elementary graph representation with the published theorem as an explicit hypothesis (not an axiom). The component partition bridge is in the paper argument, not an official Mathlib module. The checked code uses only Lean core, no sorry, native_decide, or new axiom. The shell replays are pinned to Lean 4.33.1 trust=0 and isolated Python 3. No stock official checker was run on this stage, no official file or acceptance is claimed, and co-connected wide H2 remains open.
