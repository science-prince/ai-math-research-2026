# Lifting degeneracy-decomposition obstructions through vertex fibres

**N88 / Tarsi and the Klein–Schönheim extension. Paper stage, not a solution of N88 or of an official Lean leaf.**

## 1. Statement

All graphs are finite and simple. For nonnegative integers d_1,...,d_s, a graph is *composed* if its edges can be partitioned into s layers with layer i d_i-degenerate. Allowing covers instead gives the same class because deleting edges cannot increase degeneracy.

**Fibre lifting theorem.** Let H be a graph that is not composed. Replace each vertex v by a nonempty independent fibre T_v, producing a graph S such that the quotient identifying each T_v to v is exactly H. Thus each edge of H has at least one representative between its two fibres; several distinct pairs of endpoints may represent it. For each fibre choose an arbitrary connected scaffold on T_v. For every scaffold edge xy choose any noncomposed graph A_xy and a distinguished edge ab of it. Add a copy of A_xy minus ab, identifying a,b with x,y. All added interiors are private, pairwise disjoint and disjoint from S. A one-vertex fibre needs no scaffold edges.

The resulting graph is not composed. This works with several nontrivial fibres at once, arbitrary fibre sizes, and duplicate representatives between fibres.

## 2. Proof

In a finite graph, not being d-degenerate is equivalent to possessing a nonempty induced subgraph of minimum degree at least d+1. We may take the maximal such vertex set (the (d+1)-core) but maximality will not be needed.

First, fix any proposed decomposition of the completed graph. Restrict a layer i to one copy of A_xy minus ab. If ab were added back in this layer, the resulting layer would contain a (d_i+1)-core: otherwise putting ab there would decompose the noncomposed A_xy. This core uses both endpoints, since without ab the layer was d_i-degenerate. Delete ab from the core. Every interior vertex retains at least d_i+1 neighbors in the witness and each terminal retains at least d_i. This is a private two-ended witness for layer i. It is available in **every** layer, irrespective of how the other layers were colored.

Now take the images in H of the layers restricted to S (ignore parallel repetitions within each image). The images cover H, so some image layer i is not d_i-degenerate. Fix its (d_i+1)-core W and put d=d_i. Here d≥1, since a zero-degenerate layer is edgeless before and after identifying vertices.

In each fibre indexed by W, call a copy *active* if it has positive layer-i degree in S restricted to the preimages of W. Every such fibre has at least one active copy. In a fibre with just one active copy, that copy already has at least d+1 neighbors in the union of active copies: each distinct quotient neighbor has a representative in the image layer, and the representative has no other possible endpoint in this fibre.

In a fibre with at least two active copies, choose a minimal subtree of its connected scaffold spanning all active copies. Every leaf is active. Add the private two-ended witness from every edge of the selected subtree. An active vertex in this fibre gets at least one old neighbor among active copies and at least d new neighbors from one incident witness. A nonactive vertex included in the subtree is internal and gets at least 2d≥d+1 neighbors from two incident witnesses. These neighbors are distinct because the witness interiors are disjoint and the two terminals are nonadjacent after removing the designated edge. All selected gadget-interior vertices already have at least d+1 neighbors in their own witness.

The union of all active vertices and all selected witnesses therefore has minimum degree at least d+1 entirely in layer i. This contradicts its degeneracy. ∎

## 3. Ordinary Ore and the critical-order window

Ordinary modern Ore (Dirac–Hajós–Gallai–Ore) composition is the special case of a single two-vertex fibre with one scaffold edge and a partition, not a duplication, of its neighbors. Consequently if K_c is not composed, then no c-Ore graph is composed. This conclusion concerns every member of the extremal family, not only a minimum counterexample.

Write S_d=sum(d_i) and Q_d=sum(d_i(d_i+1)/2). For n≥max(d_i)+1, summing the elimination-order edge bounds yields e≤S_d n−Q_d. If binom(c,2)>S_d c−Q_d, none of the c-Ore graphs is composed. For any c-critical composed graph, Theorem 6 of [Kostochka–Yancey, *A Brooks-type result for sparse critical graphs*](https://arxiv.org/abs/1408.0846) now gives
\[
(c+1)(c-2)n - 2(c-1)e \le y_c,\quad
y_c=\max(2c-6,c^2-5c+2),
\]
hence
\[
[2(c-1) S_d-(c+1)(c-2)]n\ge 2(c-1)Q_d-y_c.
\]
A graph of chromatic number at least c has a c-critical subgraph, and being composed is hereditary to subgraphs. Thus the same size obstruction applies to the first counterexample.

| Layers | Proposed coloring threshold | Lower bound on any counterexample |
|---|---:|---:|
| (1,2) | 5 | 16 |
| (1,3) | 7 | 36 |
| (2,2) | 7 | 29 |
| (1,1,2) | 7 | 22 |

For N88, specifically 28n−10e≤8 and e≤3n−4; at n=16 an obstruction would have exactly 44 edges. More generally, with a deficiency r=3n−4−e of the union, n≥16+5r. A triangle-free 2-degenerate layer has at most 2n−4 edges for n≥4 (peel to four vertices, where there are at most four edges); hence no counterexample with such a layer has fewer than 21 vertices. These are lower bounds, not constructions; the n=16, e=44 case is not settled here.

## 4. What a plain identification can and cannot do

For a tuple with a forest layer, ordinary splitting into a fibre of any size preserves being composed if at most one original neighbor has multiple representatives. For each nonduplicate edge, copy its original layer. Splitting vertices without duplicating any edge preserves d-degeneracy: the projection of a hypothetical core still has at least that minimum degree, since no original edge has multiple representatives. In particular the split forest components containing the distinct copies are separate.

If the unique repeated edge was in the forest, first remove it, then add all its representatives in the forest. Its neighbor is in none of the copy components before this addition; the representatives attach distinct components to that neighbor without a cycle. If the edge was in another layer, put one representative in that layer: use the copy in the neighbor's forest component if available among the representatives, and any representative otherwise. Put the other representatives in the forest; each joins a previously separate component. The nonforest layer keeps only one representative for the original edge. This gives a valid decomposition.

Unrestricted neighbor duplication is not safe, even for (1,2). In K_{4,8}, identify two vertices from its side of size eight; the quotient is K_{4,7}. The source has 32 edges on twelve vertices while a forest plus a bipartite 2-degenerate layer can have at most 11+20=31. The quotient is composed. Label four vertices 0,1,2,3 and seven vertices b_0,...,b_6. A spanning forest is given by the neighborhood rows (3), (3), (2), (2), (0,1), (1,2), (2,3) at b_0,...,b_6; its complement is 2-degenerate, for example by reversing the construction order 0,1,b_0,b_1,2,b_2,b_3,3,b_4,b_5,b_6. The two identified vertices have four common neighbors. We do not settle the worst-case threshold at two or three common neighbors; the numerical checks are recorded as such.

The gadget assumption in the fibre theorem cannot be replaced by a plain edge. Subdividing one edge ab of K_6 gives a composed graph: K_6−ab has a forest plus 2-degenerate decomposition (the attached code exhibits one); put the two new edges in separate layers, where the new vertex is a leaf in each. Merging one of those two edges recovers noncomposed K_6.

## 5. Precedent and research boundary

- R. Klein, [*On the colorability of m-composed graphs*](https://doi.org/10.1016/0012-365X(94)90025-6), Discrete Math. 133 (1994), 181–190, is classical background. The abstract was verified; the full original text was not accessible from the publisher in this check. No exhaustive priority claim is made.
- R. Klein and J. Schönheim, [*On the colorability of graphs decomposable into degenerate graphs with specified degeneracy*](https://ajc.maths.uq.edu.au/pdf/12/ocr-ajc-v12-p201.pdf), Australas. J. Combin. 12 (1995), 201–208: Theorem 2 already proves preservation under Hajós conjunction for the full tuple and Theorem 3 gives restricted cross-factor mergers after a conjunction. Those results are not claimed here. The operation proved above specifically uses independent fibres, arbitrary representatives, and a private selectable scaffold witness. This is not a proof of preservation for their unrestricted Ore merger (nor a proof of their Conjecture 2).
- Official [reduction #78212](https://github.com/lefttosolve2/open-math-agents/pull/78212) already treats the 11-vertex two-K_6 situation. Official [reduction #114916](https://github.com/lefttosolve2/open-math-agents/pull/114916) reduces a minimum counterexample to a 3-connected one and discusses the older constructions; that fact plus the cited density theorem also implies the n≥16 numerical corollary for N88. The latter is not an independent priority claim. The known smaller-boundary Lean proof on the R1.H3.R1.H2 leaf was not repeated. The new work is the general fibre argument and its explicit consequences.
- Exact official main at 4eeb2d77dc13fc6400846622a1abad8187f86b97: original N88 proof absent; R1, R1.H3.R1, and R3 listed as reductions; R1.H3.R1.H2 is a proved sibling boundary. No claim of a complete exact target, official CI, or a Lean formalization. This branch is a personal research stage.

