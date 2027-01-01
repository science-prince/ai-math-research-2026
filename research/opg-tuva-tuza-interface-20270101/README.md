# Tuza: a short split-K8 certificate and the triangle-interface profile
     
## Scope and preflight
     
These are written subcase proofs and a reusable interface rule, not a proof or disproof of the original [Tuza target](https://lefttosolve.com/p/opg-triangle-packing-vs-triangle-edge-transversal). Here ν is maximum edge-disjoint triangle packing and τ a minimum triangle edge cover. At official main `3b5adcd031a37cd28475360627c0672966527e8d`, the exact statement has blob `f807e30524f7903acb3ccb3c5e26984d69da123f` and its exact proof file returned HTTP 404. Same-name open #250799, #252414, #248271 and #252908 change only descendant reductions. The target itself was reported open with no verified solution. No official submission, Lean stock run, or remote CI was made.
     
Credit and comparison: [Ali Uyar's December preprint and Lean project](https://aliuyar.dev/math/tuza-conjecture-split-graphs/) already report the unrestricted eight-vertex-clique split case via a machine-checked finite certificate (4,735 nodes, 25,072 replies for clique size eight); [Tyler Hicks's December preprint](https://hexagonmath.org/2612.03200v1) reports a proof for all split graphs. We have not rerun either author's verification. [Zijian Zeng](https://www.preprints.org/manuscript/202608.1304) gives the shadow-cut cover and explicit eight-clique packing used below. For separator consequences, [Lucas Ismaily Bezerra Freitas's 2014 thesis](https://repositorio.ufc.br/handle/riufc/9599) already establishes that a minimum counterexample is 4-connected and proves the K5-minor-free case. We make no priority claim. The alternate split proof here needs no machine enumeration, and the separator argument gives an explicit local numerical profile and a rule for repairing its one exceptional shape.
     
## A. Split graphs with a specified clique of size eight
     
Let C be the eight-clique, I the independent part, and N_x⊆C the neighbors of x∈I. No bound is put on the number or repetition of neighborhoods. A clique edge ab is called colored by x if a,b∈N_x. The shadow Q consists of edges with some color. Within any one color, independent-side triangles can be packed exactly on a matching of clique edges; edges with different colors only conflict if their clique edges are the same.
     
### A.1. The shadow without a perfect matching
     
Write m for the matching number of Q and q=|E(Q)|. Extend a maximum matching in Q to a perfect matching M of K8. The graph K8−M decomposes into eight triangles: up to relabeling these can be taken to be
     
    017  023  045  124  136  256  357  467
     
with leave 06,15,27,34. Add one arbitrary colored triangle for every one of the m Q edges in M. They are disjoint even if some chosen colors agree, because M has disjoint endpoints. Thus ν≥8+m.
     
In a balanced 4–4 cut of C, take all 12 internal clique edges plus every crossing shadow edge. This covers G. The chance for any fixed shadow edge to cross is 4/7, so τ≤12+⌊4q/7⌋. For m=0,1,2, the standard Erdős–Gallai matching bound gives q≤0,7,13, respectively, and yields 12,16,19 as cover bounds. For m=3, q≤19 gives τ≤22. If m=3 and q≥20, Q has an isolated vertex: by Tutte, some S with size s≤3 leaves at least s+2 odd components. For s=1,2,3, the maximum total edge counts under that constraint are, respectively, 7+10=17, 13+3=16, and 18+0=18 (concentrate all remaining vertices in one permissible component). For s=0, without an isolated vertex the two odd components have order at least three and their maximum total edge count, including any other components, is at most binom(5,2)+binom(3,2)=13. A cut placing an isolated shadow vertex alone gives τ≤21. This completes the non-perfect case.
     
### A.2. The shadow with a perfect matching
     
Now ν≥12. For v∈C let r_v be the matching number in the bipartite graph between C−v and I, placing u adjacent to x when x colors vu. Put r=max_v r_v. A star cover budget is useful: for any subset B of C−v, the corresponding matching and König cover either pay the clique edge vu (left endpoint) or the spoke vx (right endpoint). They hit all mixed triangles whose clique edge goes from v to B, using at most r_v edges.
     
* If r≤4, cut C into 2+6, buy the 16 internal clique edges, and apply the star cover to each of the two centers. This gives τ≤16+2r≤24≤2ν.
* If r=7, use seven mixed triangles around a center v, and add a Fano triangle decomposition of K7 on C−v. They are edge-disjoint. The 28 clique edges cover everything, so τ≤28≤2ν.
     
It remains r=5 or 6. Fix a witnessing vertex v and a maximum star packing, with distinct colors σ(u) at its r paired leaves u. Remove v from the leaf clique W=C−v. For every color x define its residual availability R_x=N_x−{v} except that, when x=σ(u), remove u as well. This deletes precisely the opportunities to reuse a noncentral spoke from the packed star. Make a colored residual graph H on W by putting color x on all pairs from R_x.
     
If H has a two-edge path with different colors on its two edges, put the three vertices of the path together in one Fano block. This is possible by relabeling the decomposition
     
    012  034  056  135  146  236  245 .
     
Drop that block and add the two mixed triangles. Their spokes are disjoint from the star and from each other. Thus ν≥r+8. For r=5 the cut 1+7 with a star cover costs at most 21+5=26; for r=6 all clique edges cost 28. Both meet 2ν.
     
If no such path exists, two incident positive-color edges must each have exactly the same single color, since otherwise we could choose distinct colors for the path. Propagate this through each nontrivial component. A component B of size at least three therefore consists of a clique of one and only one owner x, with R_x=B, because each color contributes a complete graph and cannot extend out of its component. Components of size two can have multiple owners of their single edge.
     
First buy the seven clique edges incident to v and the nine internal edges of any 3–4 cut of W. This leaves only mixed triangles on crossing leaf pairs. For every two-vertex component, buy its pair if crossing. This accounts for all undistinguished colors having R_x of size two. A distinguished color σ(u) that is not the owner of a larger component has at most three neighbors on W (its at-most-two residual sites and possibly u), so at most one spoke covers its remaining crossing pairs. A larger component B with owner outside the star costs at most ⌊|B|/2⌋ spokes; if its owner is in the star, the cost beyond the already budgeted one spoke is at most ⌊(|B|+1)/2⌋−1≤⌊|B|/2⌋. Owners outside the star with residual size at most one need nothing else. The disjoint components have total seven sites, so all additional costs total at most r+Σ_B⌊|B|/2⌋≤r+3. Consequently τ≤19+r≤2(7+r)≤2ν. This closes the proof with explicit witnesses and covers arbitrary multiplicities.
     
The same local alternative for any split clique size k is available whenever K_(k−1) has a Steiner triangle decomposition: write n=k−1 and fix an r-triangle mixed star. Either a residual differently colored two-edge path gives ν≥binom(n,2)/3+r+1, or the monochromatic components give τ≤n+binom(⌊n/2⌋,2)+binom(⌈n/2⌉,2)+r+⌊n/2⌋. These estimates alone do not establish every k.
     
## B. Gluing along up to two edges or one shared triangle
     
Let G=G1∪G2 with every triangle in at least one piece. Put E=E(G1)∩E(G2). Either |E|≤2, or E consists of the three sides of a triangle that is present in both pieces. Suppose each piece satisfies τ≤2ν after deleting any subset of E.
     
Let a=ν(G1−E), b=ν(G2−E). For U⊆E define f(U)=ν(G1−(E∖U))−a and g(U)=ν(G2−(E∖U))−b, so both functions are monotone, integer, and zero at ∅. The exact packing formula is
     
    ν(G)=a+b+p,  p=max_(U⊆E) [f(U)+g(E∖U)].
     
A pair of packings on separately allocated interface edges is compatible; conversely allocate the interface edges according to any packed triangles (assign the shared triangle to just one piece). For covers, buying E∖U and then covering both pieces gives
     
    τ(G) ≤ 2(a+b)+|E∖U|+2[f(U)+g(U)].
     
If p=0 use U=E. If |E|≤2 with p≥1, or if |E|=3 and p≥2, use U=∅. The only remaining case is |E|=3 and p=1. If either whole profile is zero, use U=E. If some singleton has f=g=0, keep just that singleton, which costs at most two interface edges. Otherwise each singleton is positive in at least one profile. No f-positive singleton and g-positive *different* singleton are compatible with p=1; hence, after exchanging sides if needed, f is one on every nonempty set and g is zero on every proper subset, with g(E)=1. For the last conclusion, a positive proper g could be packed alongside an f-positive singleton outside it.
     
Take a cover of G1 of size at most 2(a+1). It must contain an edge e of the shared triangle. Since g(E−{e})=0, G2−e has a cover of size at most 2b. Combining them gives τ(G)≤2(a+b+1)=2ν(G). Thus the only failure of the scalar cover formula is repaired by reusing a cover edge rather than paying for it twice. The literal example K4 glued to its own K3 has exactly these profiles; the scalar formula gives 3 while the actual cover and packing are 2 and 1.
     
The same proof certifies every edge-deleted subgraph of a graph with a tree decomposition having adhesions of size at most three, provided every edge-deleted subgraph of each induced bag satisfies Tuza. Separate on any tree edge; no triangle spans two strict sides; the shared edges on a set of at most three vertices satisfy exactly the interface condition. Induct on the number of bags, including arbitrary inherited deletions. For instance the pieces can mix planar and treewidth-at-most-six graphs ([Botler, Fernandes and Gutiérrez](https://doi.org/10.1016/j.disc.2020.112281)). Minimal-counterexample connectivity consequences are credited above.
     
## What the files check
     
* `audit_split_k8.py`: constructs triangles and edge covers, then independently checks their literal incidence for 972 instances, including every proof branch; 179,831 graph triangles scanned. These are witnesses, not exact optima or the proof of the universal theorem.
* `audit_interface.js`: enumerates all normalized monotone 1-Lipschitz profiles with up to four interface edges (2 / 6 / 38 / 990) and computes the numerical bound. Three edges give one exception among 741 unordered pairs; four edges give 84 numerical exceptions among 490,545. These are failures of the bound, not counterexamples to Tuza or to any four-edge theorem. Independently computes exact packing and cover in 521 literal glued graphs, including 21 exceptional profiles, and checks the packing identity.
* `TuzaInterfaceAudit.lean`: twelve small Init bridges for arithmetic, exceptional shape, and the finite decomposition lists. The two paper theorems are not fully formalized. Exact local outputs in `RUNS.txt`.

Further local result: [sharp two-point twin reduction](TwinReduction.md), both adjacencies verified through every eight-point boundary.
