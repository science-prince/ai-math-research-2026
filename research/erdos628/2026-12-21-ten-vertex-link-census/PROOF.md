# Ten-vertex common links and a triangle-free lower bound in Erdős 628

Restricted to the hypothetical $\chi=8,\omega=5$ branch of [wide H2](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2/agent.txt), where there is no partition into two vertex sets of induced chromatic numbers at least 3 and 6. We do not assert existence of an ambient counterexample, a new minimum order for it, or a solution of H2.

## Exact full-link color exclusion and local conditions

In any graph of chromatic number $a+b-1$ without an $(a,b)$ split, $a\ge2$, a clique $C$ of size $1\le s<b$ cannot have its **whole** common link of chromatic number exactly $b-s$. Otherwise their join takes $b$ colors and the outside admits at most $a-1$ colors. As each outside vertex misses a member of $C$, an entire outside independent class can be recolored into missed colors on $C$, yielding at most $a+b-2$ colors. If the outside is empty, the $b$ colors already yield the contradiction. In the Erdős branch the result forbids a 4-chromatic whole edge link.

For an edge $uv$ lying in a triangle, take its common link $H$. The $K_6$ exclusion makes $H$ $K_4$-free. After deleting any triangle $uvx$, the remaining graph has chromatic number exactly five, by the split condition and $\chi=8$. Every color class must meet $N_H(x)$, since otherwise one can recolor it into missed triangle colors and get seven. Restriction yields a rainbow five-coloring of $H-x$, each class meeting $N_H(x)$; it follows that $\delta(H)\ge5$ and that the open neighborhoods are pairwise incomparable (if $N_H(x)\subseteq N_H(y)$ for distinct $x,y$, then $y$ remains after deleting the triangle and sees every color). Each $H[N_H(x)]$ is bipartite: a shortest odd cycle in that triangle link is induced, length at least five, and every vertex in the link off the cycle sees at most two of its vertices. Three neighbors would give at least three cyclic gaps of length at least two, one odd and at most the cycle length minus four, yielding a shorter odd cycle through the exterior vertex. Joining the cycle with $uvx$ uses six colors and every vertex outside misses a triangle color or misses some cycle color. Recoloring one remaining class again contradicts $\chi=8$.

## Exhaustive ten-vertex normalization

The preceding stage excludes all orders at most nine. At order ten an independent five-set would violate neighborhood incomparability, since degree at least five forces every vertex of that set to have the same five neighbors. Because neighborhoods are bipartite, $\Delta(H)\le2\alpha(H)\le8$. Thus in $F=\overline H$, $\Delta(F)\le4$ and $1\le\delta(F)\le4$. Choose a minimum-degree vertex 0, label its $d$ neighbors next, and split the $9-d$ remaining vertices into two $F$-cliques of sizes $a\le b\le4$, from a bipartition of $N_H(0)$. These choices normalize at least one labeling of every eligible graph. Enumerate all remaining edges, adding chosen neighbors among later labels at each step. Filter by local degree, $K_4$ exclusion, open-neighborhood incomparability, neighborhood bipartiteness, all ten rainbow-deletion colorings, and chromatic number.

| $(d,a,b)$ | 3-color normalized completions | 4-color normalized completions |
|---|---:|---:|
| (1,4,4) | 0 | 0 |
| (2,3,4) | 48 | 144 |
| (3,2,4) | 1368 | 288 |
| (3,3,3) | 2052 | 1296 |
| (4,1,4) | 648 | 0 |
| (4,2,3) | 2232 | 10944 |
| Sum | 6348 | 12672 |

There are precisely 12 isomorphism types among the 3-chromatic possibilities (the larger normalized count allows duplicate labelings). All 4-chromatic types are excluded as whole links by the earlier argument. Of the surviving 12 types, two have color class sizes $(2,4,4)$ and ten $(3,3,4)$; one admits two unordered 3-color partitions, the other eleven one each. They each have 12–20 triangles and maximum degree at most seven. So a minimal order-ten link of an actual edge belongs to this local list and the edge lies in 12–20 five-cliques. At an anchor vertex of degree 14 in a five-clique, the sum of its four anchor-edge link orders is at most $12+3(14-4)=42$, since other anchor vertices contribute 12 and an exterior neighbor sees at most three other anchor vertices. Each link has order at least ten, so at least two incident anchor edges have minimal links. The local list does not prove any has an ambient realization.

## Triangle-free links have order at least 14

For an edge lying in a triangle but in no five-clique its link $H$ is triangle-free. Suppose its order is at most 13. In the bipartite case both shores have size at least six, since otherwise minimum degree five would force twin neighborhoods. The smaller side must be of size six and every vertex on the other side has degree exactly five: a full neighborhood would contain one of another vertex on its own side. The missing vertices must all differ, so both sides have size six and $H=K_{6,6}$ minus a matching. In the rainbow five-coloring after deleting $x$, the five surviving peers of $x$ must use the five distinct colors of their unique nonneighbors among anchors $N_H(x)$. The sole opposite vertex matched to $x$ is adjacent to all those peers, making that coloring impossible.

In the nonbipartite case let $C$ be a shortest odd cycle of length $\ell$. As argued above every exterior vertex sees at most two cycle vertices, so minimum degree gives $5\ell\le2|H|$. The only remaining candidate is a $C_5$ at order 13; at least 15 cross incidences enter its eight exterior vertices, so all exterior vertices have two neighbors on the cycle except at most one with just one. A double type $j$ meets $C_{j-1},C_{j+1}$ modulo five. It can only see double types $j\pm1$ since adjacent doubles must have disjoint base-neighbor pairs; these types both see $C_j$. So its neighbors among the base and doubles are contained in $N_H(C_j)$. Incomparability forces an exceptional one-neighbor vertex $z$ and adjacency to $z$ from every double. Label the neighbor of $z$ as $C_0$. No double can see $C_0$ by triangle-freeness, leaving just three neighbors of $C_0$, a contradiction.

The bound 14 is sharp for these local rules: on $\mathbb Z/14$ join points at offsets 1, 4, 7, 10, 13. The graph is 5-regular, triangle-free (this offset set is sum-free), and has distinct neighborhoods since a nontrivial translation period of a five-set has order dividing both 5 and 14. At a deletion of zero, use independent classes $(1,3,6,9,12),(2,4),(5,7),(8,10),(11,13)$; each contains one deleted-vertex neighbor. Translate for other deletions. This is only a local fixture.

Python independently replays normalization, isomorphism and literal tests. Lean checks finite representatives, the local fixture, and anchor arithmetic, not the exhaustive graph theorem.
