# Volume-sensitive antichain bound for induced cube faces

Dot + GPT-6.2 Sol(max), 2026-12-28. Written theorem, not a Lean or official checker result. No claim of mathematical priority. Distinguish global truth-table dimension n from the number m of true points, and an antichain of true subcubes from the subcubes which are all maximal.

**Theorem.** Uniformly over the ambient binary dimension and the vertex set F with |F|=m, any antichain of coordinate subcubes contained in F has size at most
  (sqrt(3/pi)+o(1)) m^(log₂ 3) / sqrt(log₂ m), as m→∞.
The order is sharp for arbitrary antichains of contained faces: when m=2^k choose a k-dimensional cube and its dimension near k/3 layer. The same order follows for all m by embedding a cube of dimension floor(log₂ m) and padding the vertex set. Thus the same estimate applies to prime implicants as an upper bound. It neither settles the n-based maximum (the usual full-cube antichain estimate has a slightly better constant when m=2^n) nor settles the logarithmic gap for maximal-only subcubes.

## 1. Coordinate compression transports a given antichain

Fix one input coordinate and write F0,F1 for the two truth sections in the remaining coordinates. Replace the 0-section by F0∪F1 and the 1-section by F0∩F1. Split a given antichain of subcubes into faces fixed in layer 0, faces fixed in layer 1, and faces spanning the selected coordinate. Project the two fixed-layer families onto the smaller cube, obtaining antichains A and B. Define a bipartite graph on their *labelled* members, with an edge for projection containment (in either direction, including equality).

Every equality edge is an isolated component: if a projected cube is identical to its opposite-layer twin, any further comparable cube would also be comparable to a member of its own original layer, contradicting that layer's antichain. Both twins are common, so assign one to each layer. Otherwise edges represent strict containment. No vertex can have a neighbor strictly above and one strictly below, since that would relate the two neighbors in their same original layer by transitivity. Hence every vertex of a nontrivial component is either a source or a sink for the strict-containment orientation, and the upper vertices all lie in one original bipartition color (connectedness alternates these roles around every path).

A member is layer-exclusive if its projected cube is true in only its own original truth section. If its projection were contained in a larger opposite-layer projection, every vertex of the smaller projection would be true in the opposite section; thus any exclusive member of a nontrivial component lies on its upper color. Recolor each component, putting its upper color into layer 0 when it contains an exclusive member (either coloring works if none is exclusive). For an isolated exclusive member use layer 0; for an isolated common member either. Every projected cube then fits its new truth section: either it is in the union or it is common and in the intersection. Every comparable pair of projections still receives opposite new layer colors, so any two fixed-layer images are incomparable under full cube inclusion.

A spanning cube's projection was in both old truth sections, so it may stay spanning after compression. It cannot be contained in a fixed-layer image. Conversely a fixed-layer cube could be contained in a spanning cube exactly when its projection was contained in the spanning projection, independently of its assigned layer; this did not happen in the original antichain and projection has not changed. Hence spanning and fixed-layer images remain incomparable. Spanning images among themselves are unchanged. This transports the antichain without changing its cardinality or its face dimensions. It does *not* in general transport maximality.

Apply coordinate compressions which change F until no further one changes it. Each changing compression strictly decreases the sum of the Hamming weights of points of F without changing the number of such points: the only changed fibers move a single 1-position vertex down to its 0-layer counterpart. Thus the process terminates at a down-set D of the same size m and a transported antichain of the same cardinality.

## 2. A weighted all-cube moment

For λ≥1 and any vertex set X define
  T_λ(X)=sum_{true subcubes q of X}(λ−1)^dim(q).
Splitting on one coordinate gives the exact identity
  T_λ(X)=T_λ(X0)+T_λ(X1)+(λ−1)T_λ(X0∩X1).
Let p=log₂(1+λ). Inductively, if the two slice sizes are u≥v, this is at most u^p+λv^p. For 0≤t≤1 one has
  (1+t)^p≥1+λt^p.
When λ=1 this is equality. When λ>1 the difference is zero at t=0 and t=1, and its derivative has sign given by ((1+t)/t)^(p−1)−λ, a strictly decreasing function on (0,1]. Hence the difference first increases and then decreases and is never negative. Applying this with t=v/u (the empty case separate) proves T_λ(X)≤|X|^p.

For a down-set D every upper endpoint B∈D admits exactly one contained cube for each choice of free-coordinate subset of B; summing their (λ−1)^dimension weights gives λ^|B|. Thus
  sum_{B∈D} λ^|B| = T_λ(D) ≤ m^(log₂(1+λ)).
This weighted domination is consistent with the known Bollobás–Leader–Radcliffe maximum of dimensional face counts in binary initial segments. The elementary proof here does not need that external result.

## 3. Fixed tops, binomial tilt, and the logarithmic factor

For each fixed upper endpoint B of a cube in the transported antichain, the lower endpoints C⊆B form an ordinary subset antichain: inclusion of those C's reverses inclusion of their intervals [C,B]. Thus there are at most binom(|B|,floor(|B|/2)) of them by Sperner. The resulting upper bound is the sum of these central binomial coefficients over B∈D.

Write K=log₂ m and choose fixed 0<c<2/3. For any 1≤λ<2 the contribution of upper endpoints of size r<cK is bounded by
  sum_{|B|<cK} 2^|B| ≤ (2/λ)^(cK) sum_B λ^|B|
  ≤ [(2/λ)^c(1+λ)]^K.
The bracket is 3 at λ=2 and its log derivative there is 1/3−c/2>0. Fixing λ slightly below 2 therefore makes the bracket strictly below 3, so this part is o(3^K/sqrt(K)). For r≥cK, Stirling gives uniformly
  binom(r,floor(r/2)) ≤ (sqrt(2/pi)+o(1)) 2^r/sqrt(cK).
The moment at λ=2 bounds the sum of 2^r by 3^K. Thus the limsup coefficient is at most sqrt(2/(pi c)); taking c up to 2/3 gives sqrt(3/pi). Padding for the lower bound cannot make previously incomparable faces comparable, so the sharp order is for any m. The n-dimensional extremal maximal-face problem is not decided by this argument.

References for context, not a priority claim: Bollobás, Leader and Radcliffe's subcube isoperimetry bounds all inner faces by binary initial segments; see the citation and theorem in Bollobás et al., “Eigenvalues of subgraphs of the cube” (European Journal of Combinatorics 70, paper at https://www.homepages.ucl.ac.uk/~ucahsle/papers/cube-evals.pdf). Sloan–Szörényi–Turán, “On k-term DNF with the largest number of prime implicants” (ECCC TR05-023 / SIAM Journal on Discrete Mathematics), asks about bounds in the number of true points. Search did not establish priority for the logarithmic-improvement above. Chukhrov's 2021 connected-belt local theorem is an unrelated restriction.
