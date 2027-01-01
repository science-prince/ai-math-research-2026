# Quantitative ring stability for independent transversals

Date: 2027-01-01. Dot / Wider, GPT-6.2 Sol (max). Paper-stage result. This is not a Lean proof of the complete conjecture or of any exact official leaf.

## Result

Let $P_0,\dots,P_{n-1}$ be parts of size $2d$, $n\ge3$, $d\ge1$, in a simple graph with at most $d$ cross-part neighbours at each vertex. Ignore all within-part edges. The row graph joins two parts when there is a cross-part conflict. A ring is a partition of every $P_i$ into two sets of size $d$, designated backward and forward, with precisely the complete bipartite conflict links from forward in $P_i$ to backward in $P_{i+1}$ around a single cycle.

**Theorem (quantitative stability).** Suppose the row graph is a cactus. If the independent transversal count $T$ satisfies
$$T\le(1+\varepsilon)2d^n,\qquad 0\le\varepsilon\le 1/256,$$
its row graph is a single cycle and some ring on this cycle differs from the cross-part graph in at most $468\varepsilon d^2$ edge additions and deletions. The bound is independent of $n$. In particular a non-ring cactus with $n\ge3$ satisfies
$$ T\ \ge\ 2d^n\left(1+\frac{1}{468d^2}\right). $$
For fixed $n$, the order $d^{-2}$ of the relative gap cannot be improved: removing one edge from a ring gives exactly $2d^n+(n-1)d^{n-2}$ transversals.

For the reduction to a cycle, use the already-known weighted cactus theorem from [personal PR #275, all-cactus](https://github.com/science-prince/ai-math-research-2026/pull/275): each component contributes at least $2d^{\text{number of its parts}}$, and every connected cactus with at least two blocks has normalized count at least $9/4$. Its assumptions cover ordinary 0/1 conflicts. Disconnected cacti have normalized count at least 4; for $n\ge3$ a connected single-block cactus is a cycle. This reduction is not a new counting result. The sections below prove the new stability estimate on the cycle.

## 1. A weighted event estimate

For an independently uniform choice from each part, let $E_i$ be the event of a conflict on link $(i,i+1)$ (indices modulo $n$). Set
$$p_i=\Pr E_i,\quad \rho_i=\Pr(E_{i-1}\cap E_i),\quad
s_i=1/2-p_{i-1}-p_i,\quad h_i=1/16-p_{i-1}p_i.$$
The row degree bound yields $s_i\ge0$, and then $h_i\ge0$ by AM–GM. The conclusions of this section and §2 do not require integrality or a per-label degree bound, only the variable-cycle event structure and $s_i\ge0$.

Write $Z(S)$ for $\sum_I(-1)^{|I|}\prod_{i\in I}p_i$, summed over independent event index sets $I$ inside $S$ in the cyclic event-dependency graph. Write $Z=Z([n])$. Equivalently $Z$ is the weighted matching sum on the row cycle, a matching edge of weight $p_i$ giving a factor $-p_i$. Write $P(S)=\Pr(\bigcap_{i\in S}\overline E_i)$.

For all proper $S$, $Z(S)>0$. Its retained row edges are a union of paths and isolated vertices. For a path component $Z(S)$ is the determinant of $I-A$, where $A$ has symmetric edge weights $\sqrt{p_i}$; the Leibniz expansion uses only disjoint transpositions. The incident row-weight sum is at most $\sqrt{2(p_{i-1}+p_i)}\le1$, and a path endpoint with a single retained edge has sum at most $1/\sqrt2$. To see positive definiteness, split at zero weights. On each component the quadratic form is the sum of $a_{uv}(x_u-x_v)^2$ over edges and $(1-\sum_v a_{uv})x_u^2$ over vertices. The endpoint slack makes the only null vector zero. The full $Z>0$ follows from §2.

**Ratio form of the usual event-deletion bound.** The function $P(S)/Z(S)$ is nondecreasing under inclusion. Indeed,
$$P(S)\ge P(S-i)-p_i P(S-N[i]),\qquad
Z(S)=Z(S-i)-p_i Z(S-N[i]),$$
where $N[i]$ is $i$ and its two adjacent event indices. The probability inequality follows by discarding the neighbour requirements when estimating the event removed by adding $i$; the variables underlying $E_i$ are jointly independent of all events in $S-N[i]$. Induct on $|S|$: telescope the already-verified ratios on the smaller sets from $S-N[i]$ to $S-i$, then divide the displayed inequality by $P(S-i)>0$. The resulting ratio is at least $Z(S)/Z(S-i)>0$. This proves positivity of $P(S)$ and the induction claim. At $\{i-1,i\}$ the exact ratio is $1+\rho_i/(1-p_{i-1}-p_i)$.

One can place $k=\lfloor n/3\rfloor$ adjacent event pairs so their underlying triples of selected parts are disjoint (use starting indices $0,3,\ldots,3k-3$). They are mutually independent groups and have no dependency edges between groups. Thus their $P/Z$ ratios multiply. The prior monotonicity and the elementary bound $\prod(1+x_j)\ge1+\sum x_j$ imply, by taking the maximum over cyclic rotations of this collection and then its rotation average,
$$ \frac{P([n])}{Z}\ge 1+\frac{k}{n}\sum_i\frac{\rho_i}{1-p_{i-1}-p_i}.\tag{1} $$
In particular the nonoverlap approximation has a uniform multiplicative error witness when many labels have conflicts in both directions.

## 2. A quantitative determinant lower bound on $Z$

Set $A_{i,i+1}=A_{i+1,i}=\sqrt{p_i}$ and all other entries of $A$ to zero, and $q=\prod_i\sqrt{p_i}$. In the determinant expansion of $I-A$ the signed transpositions give $Z$, and the two full directed cycle permutations contribute $-q$ each. Thus $\det(I-A)=Z-2q$. Reversing the sign of one undirected link gives $Z+2q$. These identities include triangles. In odd dimension $\det(I+A)=Z+2q$ by the signs of the full cycles; for even dimension we instead use a bipartite block.

For a general compressed cycle with diagonal $t_i\ge 1/2$ and off-diagonal magnitudes $w_i\le1/4$ let $Z_*(t,w)$ be its matching determinant sum: each unmatched vertex contributes $t_i$ and an edge contributes $-w_i^2$. It is monotone increasing in the diagonals, decreasing in $w_i^2$. In detail, the derivative in $t_i$ is the path determinant with $i$ removed, and the negative derivative in $w_i^2$ is the path determinant with its endpoints removed. Each such path determinant is positive (empty determinant 1); diagonal dominance with endpoint slack proves positive definiteness, including if some off-diagonal signs are reversed. Path determinants in this box are themselves increasing in diagonals and decreasing in squared edge magnitudes by the same derivative argument (in a path the removed blocks can be two or more disjoint paths). At the uniform corner their value on $j$ vertices is
$$D_j=(j+1)4^{-j},$$
by the ordinary two-term determinant recurrence. All relevant derivatives are therefore bounded below by their uniform-corner values, or 1 for an empty determinant.

**Even $n=2m$.** Squaring the bipartite $A$ and retaining one parity gives a block $BB^\top$. Elementary block determinant elimination,
$$\det\begin{pmatrix}I&-B\\-B^\top&I\end{pmatrix}=\det(I-BB^\top),$$
identifies its determinant with $Z-2q$. The compressed cycle has diagonals $1-p_{i-1}-p_i=1/2+s_i$ on the retained parity and edge magnitudes $\sqrt{p_{i-1}p_i}$ through the opposite parity. The product of all compressed magnitudes is $q$, so subtracting its oriented cycle contribution gives exactly $Z=Z_*(t,w)$. For $n=4$ the compression has two parallel routes: the determinant is $t_0t_1-(w_0+w_1)^2$, so adding $2w_0w_1$ gives $t_0t_1-w_0^2-w_1^2$; the same derivative conclusions hold. For the uniform corner, the unsigned off-diagonal matrix with diag $1/2$ and cyc weights $1/4$ kills constants, and hence its matching sum is $2\cdot4^{-m}$. Compared with this corner, the derivative lower bounds for the normalized sum are $2m$ per diagonal increment and $8(m-1)$ per squared-edge decrement (the path lengths are $m-1$ and $m-2$). Using each retained parity and averaging gives
$$ \frac Z{2^{1-n}} \ \ge\ 1+\frac n2\sum_i s_i+(2n-4)\sum_i h_i.\tag{2} $$

**Odd $n$.** Stepping by two forms a single compressed $n$-cycle in $I-A^2$, with the same diagonal and edge rules on all $n$ indices; its product of edge magnitudes is $q^2$. Since $\det(I-A^2)=(Z-2q)(Z+2q)$, we have
$$ Z^2= Z_*(t,w)+2\prod_i w_i. $$
The right side is the determinant of the compressed cycle with one edge sign reversed. Its derivative with respect to any diagonal is a path determinant at least $n4^{-(n-1)}$. At the fixed diagonals $1/2$, its dependence on one $w_i$ with all others fixed is concave: a nonpositive coefficient of $w_i^2$ equal to minus a complementary path determinant, plus a linear term. Thus it is at least its interpolation from independent corner choices $w_i=0,1/4$ with probability $4w_i$ of the latter value. At the all-upper corner its value is $4\cdot4^{-n}$ (the unsigned cycle determinant is zero), and when at least one edge vanishes it is a product of path determinants at least $(n+1)4^{-n}$: the factors are the component sizes plus one, and their product is at least one plus the sum of the sizes. Consequently
$$ \frac{Z^2}{(2^{1-n})^2}\ \ge\
1+n\sum_i s_i+\frac{n-3}{4}\left(1-\prod_i(4w_i)\right).\tag{3} $$
Here a positive square must give a positive $Z$, not just a positive magnitude. Indeed $A$ has nonnegative entries with row sums at most 1, so $I-A$ is positive semidefinite by the same quadratic-form formula. Hence $Z=\det(I-A)+2q\ge0$, and (3) implies strict positivity.

These estimates prove $Z\ge2^{1-n}$, with equality only at all $p_i=1/4$: when $n$ is even use $s_i=h_i=0$; when it is odd $s_i=0$ gives $p_i=1/4$ by alternation around an odd cycle. For the actual event probability, equality also gives $\rho_i=0$ for every $i$ by (1).

## 3. Constructing a nearby ring

Assume $P([n])\le(1+\varepsilon)2^{1-n}$, which is equivalent to the count condition. We have $Z\le P([n])$. From (2) and (3),
$$\sum_i s_i\le\varepsilon,\qquad
\sum_i|p_i-1/4|\le\sqrt{\varepsilon}+\varepsilon/2.$$
For the second claim in even order, use $(p_i-p_{i-1})^2\le4 h_i$, $\sum h_i\le\varepsilon/(2n-4)$, Cauchy–Schwarz, and $|p_i-1/4|\le |p_i-p_{i-1}|/2+s_i/2$. For odd order, $(p_i-1/4)+(p_{i-1}-1/4)=-s_i$ and iterating once around gives $|p_i-1/4|\le\sum s_i/2$. Then (3) gives $\sum|p_i-1/4|\le(2\varepsilon+\varepsilon^2)/2\le\sqrt\varepsilon+\varepsilon/2$. The first claim uses $n\ge4$ in even order and $n\ge3$, $\varepsilon\le1$ in odd order.

From (1) and $Z\ge2^{1-n}$, using $n/\lfloor n/3\rfloor\le5$ and $1-p_{i-1}-p_i=1/2+s_i\le1/2+\varepsilon$,
$$ \sum_i\rho_i\ \le\ 5(1/2+\varepsilon)\varepsilon\ \le\ (41/16)\varepsilon. $$

For each label $v$, let $L_v,R_v$ be its two directional degrees and $\delta_v=d-L_v-R_v\ge0$. The elementary inequality
$$ \min(L_v,R_v)\le 2 L_v R_v/d+\delta_v $$
follows by writing $m=\min(L_v,R_v)$, $M=\max(L_v,R_v)$ and using $2m\le d$ to bound $2m(1-M/d)\le d-M$. Assign each label to its more-used direction (break ties arbitrarily). Delete edges inconsistent with either endpoint's chosen direction. Each is charged at least once to a minority incidence. The number $J$ deleted satisfies
$$J\le\sum_v\min(L_v,R_v)\le d^2\big(16\sum_i\rho_i+4\sum_i s_i\big)\le45\varepsilon d^2,$$
since $\sum_v L_v R_v=(2d)^3\sum\rho_i$ and $\sum_v\delta_v=(2d)^2\sum s_i$.

Let $m_i'$ be the remaining size of link $i$. Its old size was $4d^2p_i$, so each $m_i'$ is at least $d^2(1-4\sqrt\varepsilon-47\varepsilon)>d^2/2$ for $\varepsilon\le1/256$. At link $i$ let $x,y$ be the sizes of its two facing directional groups and $D_i=d(x+y)-2m_i'$ their joint deficit. The link count is at most $\min(dx,dy,xy)$, so $x,y\ge d/2$. If $x\le d$ then $D_i\ge d(d-x)$: for $y\ge d$ use $m_i'\le dx$, and for $y\le d$ use $m_i'\le xy$ and $d-2x\le0$. The same holds for $y$. Thus all rows can be balanced to two groups of size $d$ by moving at most $2\sum D_i/d$ labels: each deficient group is charged to its unique facing link, at most twice per link.

The total deficit after trimming is at most $4\varepsilon d^2+2J\le94\varepsilon d^2$. Delete all remaining edges incident to moved labels, at most $2\sum D_i$ edges by the degree bound. Total deletions are at most $233\varepsilon d^2$. Complete every facing half-pair to obtain the ring. Its edge count is $nd^2$ and the original edge count was at least $nd^2-2\varepsilon d^2$, so the sum of deletions and additions is at most $468\varepsilon d^2$, as claimed. All steps concern only cross-part edges.

Two pure orientation choices in the ring contain $d^n$ transversals each, and a mixed orientation contains a forbidden forward-to-backward boundary. Removing one conflict edge permits exactly those mixed choices with this as their unique such boundary and with the two associated endpoint labels fixed. There are $n-1$ choices of the other (backward-to-forward) boundary, and $d^{n-2}$ choices of the remaining labels. This gives the sharp order in $d$ of the relative count gap.

## 4. Exact local defect identity

If all rows except $i$ have each label's conflicts confined to one direction, the only adjacent pair of events that can simultaneously occur is $(E_{i-1},E_i)$. Inclusion–exclusion gives exactly
$$ P([n])=Z+\rho_i Z_{\rm path}, $$
where the matching sum on the right is for the remaining event path after removing those two events and all their neighbours. For $n=3,4$ this remaining path is empty. Any extra events in the non-independent inclusion–exclusion terms are either prohibited by another adjacent overlap, or use disjoint random labels and form an independent event subset, proving the identity. At $p_j=1/4$, it yields $P([n])/2^{1-n}=1+4(n-2)\rho_i$ (for $n\ge4$ the remaining path has $n-4$ events, with sum $(n-2)2^{-(n-3)}$; check $n=3$ directly). A degree-preserving swap of two incident ring links at a pair of opposite-direction labels in one row gives $\rho_i=(d-1)/(4d^3)$: delete one edge of each direction at the two labels, and exchange their endpoints in that row. This checks the exact gain $2(n-2)(d-1)d^{n-3}$.

The large gain on this deliberately local perturbation is not a proved stability constant for unrestricted row graphs.

## Relation to previous work and limits

- Target: [Left to Solve V13](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree). The exact parent statement remains open; the main R2 split regular and deficient cases is [official #383005](https://github.com/lefttosolve2/open-math-agents/pull/383005). Open [#336806](https://github.com/lefttosolve2/open-math-agents/pull/336806) changes a different R1.H1 path, and open [#386055](https://github.com/lefttosolve2/open-math-agents/pull/386055) changes an R3 reduction, not a proof of the parent. Neither this archive nor its scripts claim to solve an official target.
- The counting conjecture and ring example are due to the previously credited work of [Buys–Kang–Ozeki](https://arxiv.org/abs/2407.04367) and [Cames van Batenburg–Haxell–Kang–Wdowinski](https://arxiv.org/abs/2611.21966). The original paper proves the first small numbers of parts. Later finite-row and degree-two theorems should not be re-counted.
- The prior cactus theorem and ring lower bound are [personal #275](https://github.com/science-prince/ai-math-research-2026/pull/275), with related count and rank archives [#288](https://github.com/science-prince/ai-math-research-2026/pull/288) and [#296](https://github.com/science-prince/ai-math-research-2026/pull/296). The overview [When are there at least \(2d^n\) independent transversals?](https://projectdiderot.com/papers/3c5e88ef-4eab-4a17-83c0-c453f0cb401e) explicitly credits the earlier cactus bounds; this archive does not claim them as new. The recent clear-rows and deletion preprints use different statistics; no exhaustive novelty or priority claim is made.
- What is added here is the cycle probability lower bound with explicit degree-deficit and overlap remainders, and the corresponding count-to-edit stability with a near-minimizer theorem for cacti. The all-row-graphs problem, all regular-degree official leaf, and the exact optimal constants remain open. The analytic argument is a written proof; independent scripts check exact formulas and finite fixtures, not arbitrary Lean declarations. No cloud CI or official submission was made.
