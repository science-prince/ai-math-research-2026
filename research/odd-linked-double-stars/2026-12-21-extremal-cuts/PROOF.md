# Odd-linked double stars under a red component cap

This restricted classification addresses [the odd-linked double-star Ramsey problem](https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars), not the unrestricted official conjecture. The two starting cuts are the standard lower-bound constructions; see [Karamchedu and Klawe](https://arxiv.org/abs/2110.07779). We classify allowable blue edges inside the large red component and do not claim priority beyond what is checked.

For $n,m,p\ge2$, let $T$ consist of a path on $2p+1$ vertices and $n,m$ leaves at its two ends. Write $b=p+1$, $a=n+m+p$, $t=a+b$ and $N=\max(2a-2,a+2b-2)$. The short side of the bipartition is the two centers together with alternate path vertices; the other side has size $a$. In a two-coloring of $K_N$ whose red components all have at most $t-1$ vertices, absence of a monochromatic $T$ is equivalent to one of these cases:

1. Red is exactly the disjoint union of two $(a-1)$-cliques, possible precisely when $n+m\ge p+2$.
2. There is one red component of size $t-1$, with $b-1=p$ exterior vertices, possible precisely when $n+m\le p+2$. The internal blue edges of the large component consist of at most one edge if $p\ge3$, or form a matching if $p=2$. Edges among the exterior vertices are arbitrary.

Both cuts are available at equality $n+m=p+2$. At order $N+1$ the same red-cap hypothesis forces a blue $T$.

## Proof

All crossing edges between red components are blue, and red cannot contain $T$ by connectedness. At order $N$ let $M$ be the largest red component. If $M\le b-1$, greedily take entire components until their total first reaches $b$. It lies in $[b,2b-2]$, leaving at least $a$ exterior vertices. If $b\le M\le N-a$, take the largest component for the short-side host and its exterior for the long side. Both give a blue $K_{a,b}$. Otherwise $M\ge N-a+1\ge a-1$.

When $M=a-1$, necessarily $N=2a-2$. If the exterior is split among at least two red components, place one long-side leaf and its parent in two different exterior components. Put the other $b-1$ short-side vertices elsewhere in the exterior, possible since $a-1\ge b+1$. Put the remaining $a-1$ long-side vertices in the largest component. All required edges are blue across components. This leaves only two equal components. If an internal blue edge exists in either, use it for the same leaf-and-parent move, placing all short-side vertices in the same block as that edge, and all remaining long-side vertices in the other block. Without that edge, the bipartition capacities forbid $T$.

When $M\ge a$, an exterior of size at least $b$ again gives blue $K_{a,b}$. Otherwise $N\ge a+2b-2$ and $M\le a+b-1$ give exactly $M=t-1$ and exterior $b-1$. Comparing the two expressions for $N$ gives the stated parameter thresholds and tie. At order $N+1$, the same greedy and middle cases apply with $N+1$ replacing $N$. If they both fail, then $M\ge N-a+2\ge a$ but exterior $\ge N+1-(t-1)\ge b$, so the blue embedding always exists.

Consider the large cut. The tree vertices sent to the exterior form a set $S$ of size at most $p$. The edges incident with $S$ number at most the sum of its tree degrees, at most $(n+1)+(m+1)+2(p-2)=n+m+2p-2$. The tree has $n+m+2p$ edges, so a blue copy needs at least two internal blue edges. If two share a vertex, choose an interior short-side path vertex; move it from the exterior into the large component, where its two long-side neighbors already go. Map these three vertices to the internal blue two-edge path. The other short-side vertices fit in the exterior, and every other required edge is crossing blue.

For $p\ge3$ two disjoint internal blue edges also suffice. Select $p$ exterior path vertices including both centers with gaps $3,3$ and then $p-3$ gaps of 2 along the path, totaling $2p$. After deleting these vertices, only two disjoint edges and isolated vertices remain, so they fit inside the large component. This proves the $p\ge3$ classification.

For $p=2$ with an internal blue matching, a center in the large component has at least two neighbors exterior (degree at least three, at most one inside). If the other center is exterior, it is not its neighbor and leaves only one exterior slot. If both centers are inside, their disjoint neighbor sets require four exterior slots. Both centers cannot be exterior either: the remaining three internal path vertices induce two adjacent edges. Thus the matching does not allow a copy. The classification constrains only edges internal to the large component and does not constrain exterior colors.

For $n=m=p=2$, the resulting number of color-preserving types is 11: the one balanced type and five matching sizes in the order-eight giant times two choices for the sole exterior edge.

## Verification

Python replays 10,678 literal component cases and 352 giant-cut matching cases. The Std-only Lean file checks five supporting arithmetic facts, not the complete paper proof. Neither manuscript nor replay is an official submission.
