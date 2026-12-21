# Erdős 583 H3: unpadded bouquets with prescribed mixed arms

Exact target checked against the Left to Solve R3.H2.R1.H3 [agent TXT](https://lefttosolve.com/p/Erdos583.erdos_583.R3.H2.R1.H3/agent.txt), edition 2026-12-21 07:34 UTC. This is a constructive **subclass** of the literal target, not a proof of that target. The global splice is the pinned Walecki method already used in the local #286 proof collection. The new part replaces that collection's shared-hub odd-petal bank's extra terminal spokes and its separate long-arm patch's auxiliary spoke by prescribed arms with an exact complement inventory. No arbitrary branching, arbitrary cactus, or global literature novelty is claimed.

## Statement

A block is a bouquet of any finite list of **odd petals** (simple cycles of lengths at least 3) and positive-length **arms** (simple paths with one end at the hub). Petals and arms meet only at the hub. An arm of length $\ell$ is measured in edges and uses exactly $\ell$ leaves, where “leaf label” means any nonhub vertex; only its remote endpoint has degree one. Empty petals are allowed. Nonempty blocks in either of the following modes are supported:

* **A, even tile offset.** If there are petals, their bank has two prescribed odd-length terminal arms. The remaining arms are partitioned into odd–odd pairs or even–even pairs with at least one of the two lengths at least 4. Without petals there are no required terminal arms; all arms must be paired as above.
* **B, odd tile offset.** There is one prescribed odd-length anchor arm. If petals are present the bank has two prescribed even-length terminal arms. All other arms are partitioned into even–even pairs, including (2,2). Without petals the anchor may be the only arm.

A block has precisely
$$s=1+\sum_{\ell\text{ petal}}(\ell-1)+\sum_{\ell\text{ arm}}\ell$$
vertices; construction adds no isolated labels, surplus spokes, or other complement edges. Blocks of either mode may be placed on consecutive disjoint intervals, or with consecutive intervals sharing their single boundary vertex, on an even ambient number $N$ of vertices. The graph whose missing edges are exactly the union of the prescribed block edges has an edge partition into at most $N/2$ simple paths. If padding is used only to make a general ambient placement even, it is not part of a block. The two-identical-disjoint-copy application below needs no padding at all.

## 1. Integer rows and the hub switch

On integer labels put $Z_r(i)=r+i/2$ for even $i$ and $Z_r(i)=r-(i+1)/2$ for odd $i$. The longest initial segment in $[L,M]$ has last index $\min(2(r-L),2(M+1-r)-1)$. Each $x<y$ in the interval occurs in exactly one original segment, in row $r=\lfloor(x+y+1)/2\rfloor$ at step $y-x$: for even distance the pair is ordered $x,y$, for odd distance $y,x$; all preceding terms are between $x$ and $y$. Conversely every adjacent pair in an integer row has sum $2r$ or $2r-1$ and absolute difference its step, so its owner is unique.

Work first on $[0,M]$ with hub 0. For one active pair $(2j-1,2j)$, $2j\le M$, row $j$ ends $2j-1,0,2j$. Delete that occurrence of 0, closing the segment with the shortcut $(2j-1,2j)$. This deletes exactly the two desired hub spokes and temporarily duplicates the shortcut, originally the first edge of donor row $2j$. Drop the first vertex of the donor row to transfer this edge. The donor's first edge lies entirely in positive labels. If a row is also a recipient, that positive first edge and its terminal occurrence of 0 are distinct; the two edits commute. A row with recipient index 1 cannot be a donor. Every terminal pin remains in place.

When trimming just the first edge for an ordinary corridor, row $r$ drops edge $\{r-1,r\}$, with $r$ the high endpoint. The construction uses corridors containing no active donor root; an even label begins a corridor immediately after an active split and is never the high endpoint of its first trim. At every end of a petal's corridor the last label is odd; the next active donor is its successor and is excluded. All other pairs are inactive there. Ordinary trims are positive and commute with removal of 0 at a shared recipient row (when $r\ge2$ the first step is positive; the dedicated $r=1$ anchor case is separate below).

## 2. Ordinary pair and odd-petal bank

After offset $a$, let a pair have lengths $L,R$ with $x=a+L$ odd. On $[a+1,a+L+R]$, activate only $(x,x+1)$. The missing left arm is $0,x,x-1,\ldots,a+1$, and the right one is $0,x+1,\ldots,a+L+R$. Delete the consecutive positive edges by the ordinary first-edge trims on their corridors. The two intervals have exactly $L$ and $R$ labels. The offset parity does not change: $L,R$ have the same parity. This gives odd–odd pairs at an even offset, and every even–even pair at an odd offset.

For a nonempty odd-petal bank, use that same left arm, and start at $q=x+1$ after activating the first pair. For each petal of length $\ell$, delete the consecutive positive edges on $[q,y]$ where $y=q+\ell-2$. The active spokes to $q$ and $y$ form the two hub ends of this petal. Here $q$ is even and $y$ odd, so activate $(y,y+1)$ for the next start or right arm. End with the ordinary right arm from the last $q$. The petal uses exactly $\ell-1$ labels, each petal interval is disjoint, and consecutive active pairs belong to adjacent components. The left and right places are occupied by the prescribed arms and **not** by surplus spokes. Sums of the petal widths are even, preserving the offset parity for later pairs.

## 3. Positive 2+4 seed at an even offset

There is an exact six-label seed. On $[b+1,b+6]$ for even $b$, activate $(b+3,b+4)$. In the following table every entry is expressed relative to $b$. For the root 4 entry in the old column the donor first edge $4,3$ was already dropped (and transferred by the hub switch); the other old entries are the original positive prefixes. Replace them with the new positive prefixes.

| root | old effective prefix | replacement |
|---:|:---|:---|
| 1 | 1 | 1 |
| 2 | 2,1,3 | 1,2,3 |
| 3 | 3,2,4,1,5 | 2,4,1,5 |
| 4 | 3,5,2,6,1 | 3,6,1 |
| 5 | 5,4,6,3 | 4,6,5,3 |
| 6 | 6,5 | 5 |

These lists preserve their pins and use only original vertices of their own effective prefix. The combined new edge inventory differs by exactly the path $3,1$ and the path $4,5,2,6$. In particular the positive transferred edge $3,4$ is not touched by this table. The removed spokes give arms of lengths 2 and 4. Every modified prefix stays inside a positive interval. A hub switch (even one caused by a different tile with recipient index in this tile) cannot change these prefixes: it removes 0 outside them and keeps the terminal row pin. Combining operations at a prefix boundary is also safe because the endpoint is unchanged.

To implement an even–even pair $L,R$ at an even offset $a$, order it with $R\ge4$ and let $b=a+L-2$. Extend remote end $b+1$ left over $[a+1,b+1]$ and extend $b+6$ right over $[b+6,b+R+2]$, using just ordinary first-edge trims. The left extension's largest possible root is $b+1$, whose seed row is unchanged; the right extension's first root is $b+7$, beyond the seed. Neither extension encounters an active donor. These add $L-2$ and $R-4$ edges to the two arms. The ending label $b+R+2=a+L+R$ accounts for every label in the pair. This does not claim an even-offset (2,2) seed.

## 4. The parity-shifting anchor, and why its roots are clean

For any odd $L\ge1$, start by dedicating labels $[1,L]$ to the anchor. With $r_0=(L+1)/2$, the prefix $Z_{r_0}(0),\ldots,Z_{r_0}(L)$ fills $[0,L]$ and ends $L,0$. Drop exactly its first $L$ edges, retaining 0 as its splice point. If the ambient row continues, the next edge $0,L+1$ is retained. When $L=1$, this is the only intentional deletion of a first edge incident to 0.

Every later activated pair has first label $2j-1>L$, whence recipient $j>r_0$, and donor root $2j>L$. All later ordinary corridor roots are also $>L$. Thus the anchor row is **neither a donor nor a recipient**, no later trim touches it, and there is no positive seed in Mode B. Subsequent offsets are odd, so arbitrary even pairs (including length 2 twice) and bank terminal even arms use the ordinary construction. The new active spokes reach only labels $>L$ and cannot overlap the anchor, and other edits' positive tile supports are pairwise disjoint. In Mode A all prior fixed partial constructions are only reference points; no old auxiliary spoke or deleted edge is silently carried into a new block.

## 5. Splicing into one edge partition

For $N=2m$, modular rows $r=0,\ldots,m-1$ run $Z_r(0),\ldots,Z_r(N-1)$ modulo $N$. Each is a simple Hamilton path, the opposite orientation is row $r+m$, and edges of different chosen rows have distinct sum classes $2r-1,2r$ modulo $N$. Their total inventory is $K_N$. Each translated local row is literally the same **nonwrapping prefix** of the corresponding oriented modular row. Every modified prefix uses only vertices of the original prefix and retains the last vertex. Distinct block intervals share at most one vertex and therefore no edge; at their shared label the right interval has a singleton row, so no two nontrivial substitutions compete for the same oriented root. If both ends of a Hamilton path are repaired, the two old prefix segments are edge-disjoint and overlap at most at the retained pin. Thus one joins the respective replacements to the retained middle (and reverses the other replacement), obtaining a simple path whose total inventory over all rows is exactly $K_N$ minus the declared block edges. Empty edge sets in resulting rows may be discarded.

## 6. Literal H3 examples with a large actual-even clique

Take two identical disjoint copies of a supported block, local size $s\ge4$, whose hub's missing degree $2\,\#\text{petals}+\#\text{arms}$ is at least 3. Then $N=2s>6$ is exactly even, the actual graph contains the complete cross graph $K_{s,s}$ (thus is connected and all degrees are at least $s\ge4$), and its missing graph cannot be contained in a spanning cycle because a hub has missing degree at least 3. These verify the literal graph guards. No complete proof for arbitrary graphs meeting the guards follows.

Since the full ambient degree $N-1$ is odd, even-degree vertices of the **actual** graph are exactly the odd-degree vertices of the missing graph. In a block they are all distinct remote arm endpoints, and also the hub exactly when there are an odd number of arms. In Mode A the hub is even in the missing graph and the remote endpoints are pairwise nonadjacent there, even if some arms are length 1. In Mode B the hub is odd in the missing graph. If the anchor has length at least 3, every arm has length at least 2, so the hub is nonadjacent to all these remote endpoints in the missing graph as well. The actual-even induced graph is then a clique on precisely $2(\#\text{arms}+\mathbf1_{\rm Mode\,B})$ vertices for two identical disjoint copies. The decomposition still holds for an anchor of length 1 but the clique condition fails: the missing edges within the even set are exactly the two hub–anchor-tip edges. These claims do not presume the actual-even set is empty or a forest.

The family has arbitrarily many arms per hub and unbounded even clique size. E.g. Mode B with odd petals 5 and 7, anchor length 3, terminal arm lengths 2 and 2, and $k$ further $(2,2)$ pairs has $s=18+4k$ and clique size $8+4k$; $k=20$ is the 88-clique replay. For two disjoint copies of a petal-free supported block with $s\ge4$, the missing graph has exactly $N-2$ edges; because a path has at most $N-1$ edges, $N/2-1$ paths cannot cover $K_N$ minus these edges. In this subfamily the upper bound $N/2$ is sharp.

## Verification boundary

The proof above supplies the unbounded graph argument. The Lean file checks the local integer arithmetic and three exact finite edge-inventory/pin claims (the positive seed, a Mode-A bank, a Mode-B anchor+bank+pairs) with kernel reduction. It does **not** formalize the general pinned splice, graph-family theorem, or official H3. An independent exact Python replay recomputes local row ownership and compares inventories, independently recovers the arms/petals from connected components after removing the hub and checks the leaf counts against the requested sizes, then rebuilds whole modular rows including double-end/shared-pin cases. The result qualifies only as a personally archived stage, not as an official target solution.
