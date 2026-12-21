# Exact rounding obstructions beyond the staged follow-up
These disprove two proposed proof steps, not the main count conjecture or the unrestricted effective-mass bound.

## A. Alternating-cycle rounding can lose at both endpoints

For $d=2$ and four 4-vertex layers $L,U,V,R$, let the three conflict matrices in order $LU,UV,VR$ be the following integer matrices **divided by 2** (all indices are zero-based).

$$
 A=\begin{pmatrix}2&0&0&0\\0&1&2&1\\0&0&0&2\\0&1&1&0\end{pmatrix},\quad
 B=\begin{pmatrix}0&2&0&0\\2&0&0&0\\0&0&1&0\\0&0&0&1\end{pmatrix},\quad
 D=\begin{pmatrix}1&1&0&0\\0&0&0&2\\0&1&2&0\\1&2&0&0\end{pmatrix}.
$$

The entries equal to 1 form precisely the ten-edge alternating cycle listed below. For a parameter $t\in[-1,1]$, update those entries in the displayed doubled matrices by the indicated multiples of $t$:
$$
\begin{array}{c|rrrrrrrrrr}
\text{entry}&A_{1,3}&A_{1,1}&A_{3,1}&A_{3,2}&B_{2,2}&D_{2,1}&D_{0,1}&D_{0,0}&D_{3,0}&B_{3,3}\\
\text{sign}&+&-&+&-&+&-&+&-&+&-
\end{array}
$$
At each cycle vertex one incident change is positive and one negative, so every degree is constant. All midpoint degrees are at most $2$, all weights remain in $[0,1]$, and each outside arm has normalized mass $5/4>1$. At $t=\pm1$ all entries are integral weights.

The exact total effective mass between $L,R$ is $10/128$ at $t=0$, and $8/128$ at **each** of $t=\pm1$. In all three calculations the only positive deficit is the pair $(x,y)=(1,1)$. The total normalizing denominator is $2^3d^2$ for each deficit, then another $d^2$ for the masses of $L,R$. The three matrices and cycle are encoded in the sibling checker, which exhausts all $4^4$ tuples at each of the three parameter values.

Consequently the ordinary alternating-cycle rounding idea is not convex even for one fractional cycle, and neither feasible integral endpoint improves the midpoint. The set of fractional edges is this single cycle, so the only degree-preserving integral endpoints with every currently integral coordinate frozen are these two. Rearrangements allowed to change other coordinates are not ruled out.

## B. No literal pointwise two-part substitute in a heavy unbalanced arm

Let $d=2$. Between $P$ and $R$ put a six-cycle on 3+3 vertices and add one isolated vertex $p_0,r_0$ on each side of that arm. Join a chosen outside vertex $x$ to $p_0$, and another outside vertex $y$ in a different part to $r_0$. For the fixed outside configuration containing $x,y$, exactly $3^2-6=3$ choices extend through $P,R$. If needed for exact saturation, attach a second outside neighbor to each of $x,y$ in auxiliary parts, and fix different choices in those parts; this preserves the counts conditional on the given outside choices.

In the common proposed pair merge at target degree $d'=d^2=4$, other original parts are cloned $d=2$ times and $P,R$ would be replaced by a virtual part of size $2d^2=8$. Each clone of $x$ or $y$ releases degree only $2$ when its original edge into the merged parts is removed. If new edges to the virtual part spend at most those released capacities and no new outside constraint removes the fixed outside choice, the given choices leave **at least four** virtual options (at most 2+2 blocked). Hence no adjacency assignment, even fractional, can realize such a pointwise-dominating virtual part for this configuration. An unbalanced-arm argument must use additional averaging, retain more state, or transform outside constraints rather than only spending these released local budgets.

