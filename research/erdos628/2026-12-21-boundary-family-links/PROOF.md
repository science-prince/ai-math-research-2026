# A common-neighborhood bound on an Erdős 628 boundary family

Let $a\ge3$, put $r=a+2$, and suppose $\chi(G)=2a+2$, $\omega(G)\le a+2$, and there is no vertex partition into induced subgraphs of chromatic numbers at least $a$ and $a+3$. For an $(a-1)$-clique $C$ with nonempty common-neighborhood graph $H$, write $m=|H|$. Then
$$
m\ge r+1+\lceil r/2\rceil.
$$
The bound increases by one if $r$ is even or $r\equiv1\pmod4$. This is a local necessary condition in a hypothetical counterexample, not a theorem excluding the counterexample or solving the registered H2.

## The local graph constraints

For $x\in H$, the $a$-clique $T=C+x$ can be deleted leaving a graph of chromatic number exactly $r$: at most $a+2$ by the excluded partition and at least $a+2$ by the original chromatic number. Every color in any $r$-coloring of the remainder must be represented in the common neighborhood of $T$. Otherwise the corresponding independent class can all be recolored into missed colors of the distinct colors on $T$, using at most $2a+1$ colors. Thus $\delta(H)\ge r$. Distinct $x,y$ cannot have $N_H(x)\subseteq N_H(y)$: looplessness implies they are then nonadjacent, and the coloring for $T$ would force $y$ to have a neighbor in every color class. Also $H$ is $K_4$-free, since $C$ would extend such a clique to size $a+3$.

Every neighborhood of $H$ is bipartite. Otherwise its shortest odd cycle is induced and of length at least five, since the neighborhood is triangle-free. Within that neighborhood every vertex outside the cycle has at most two cycle-neighbors: three or more give cyclic gaps at least two, one odd and at most the cycle length minus four, producing a shorter odd cycle. The join of the cycle with $T$ has chromatic number $a+3$. Every vertex outside this join misses one of its colors under the distinct $a$ colors on $T$ and three on the cycle (it misses a vertex of $T$ or sees at most two cycle vertices). The rest is at most $(a-1)$-colorable by the partition hypothesis; recolor one class into missed colors and use at most $a-2$ new colors for the rest. This contradicts $\chi(G)=2a+2$.

Minimum degree gives $m>r$, and equality $m=r+1$ would give a complete graph, forbidden. An independent set of size $m-r\ge2$ would have all its members adjacent to precisely the same $r$ vertices, impossible. Since each neighborhood is bipartite, $r\le\Delta(H)\le2\alpha(H)\le2(m-r-1)$, proving the baseline.

## Odd degree threshold

Write $r=2s+1$, $s\ge2$, and suppose the baseline is attained, $m=3s+3$. Then $2s+1\le\deg_H\le2s+2$. Suppose $x$ has degree $2s+2$ in $H$ and write $F=\overline H$, $Y=N_F(x)$, $|Y|=s$. A bipartition of $N_H(x)$ gives two $(s+1)$-cliques $A,B$ in $F$, since $\alpha(H)\le s+1$. Every vertex of each such clique needs an exterior edge, to avoid closed neighborhood containment in a clique mate, and has exactly one because $\Delta(F)\le s+1$. Two vertices of the same clique cannot use the same exterior neighbor, since they would have equal closed neighborhoods. As $|Y|=s$, there is at least one crossing matching edge $ab$ from $A$ to $B$.

Now $N_H(a)=(B\setminus\{b\})\cup\{x\}\cup Y$, of size $2s+1$. As it is bipartite, its partition into two $F$-cliques has sizes $s,s+1$. The clique containing $x$ cannot be of size $s+1$: it would contain all of $Y$, making the closed neighborhood of $x$ contained in that of any $y\in Y$. At size $s$ that clique leaves exactly one $y\in Y$ to join all of $B\setminus\{b\}$, giving equal closed neighborhoods for two of those $s\ge2$ vertices. This excludes $x$, so $H$ would have to be $r$-regular. If $s$ is even then $m=3s+3$ is odd and odd-degree regularity is impossible. If $s$ is odd no improvement is asserted.

## Even degree threshold

Write $r=2s$, $s\ge3$, and suppose $m=3s+1$. The bounds on degree force $H$ to be $2s$-regular; $F$ is $s$-regular. For any $x$ again let $Y=N_F(x)$, and let $A,B$ be the two $s$-cliques partitioning $N_H(x)$. Every vertex in either uses exactly one exterior edge. A crossing edge $ab$ would give a bipartite $N_H(a)=(B\setminus\{b\})\cup\{x\}\cup Y$ whose $F$-clique containing $x$ must use $s-1$ of $Y$. The leftover $y$ joins all $s-1\ge2$ vertices in $B\setminus\{b\}$, again creating equal closed neighborhoods. So no crossing edge exists. Both $A$ and $B$ attach bijectively to $Y$ by incomparability. Therefore $F[Y]$ is $(s-3)$-regular: each $y$ uses three exterior edges, to $x$ and one vertex in each of $A,B$. For $a\in A$ attaching to $y$, its bipartite $H$-neighborhood consists of $B$ and $\{x\}\cup(Y\setminus\{y\})$, and the $F$-clique containing $x$ must have size $s$. This forces $Y\setminus\{y\}$ to be complete, whereas every vertex of $F[Y]$ misses two other vertices in $Y$. Contradiction.

For $a=3$ this gives the ten-vertex triangle-bearing edge-link bound by an entirely structural argument. The broader parameter claim and the local-to-global arguments are paper proofs.

The included Lean file checks only the integer rearrangement and threshold formulas.
