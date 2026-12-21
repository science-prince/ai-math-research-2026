# Erdős 1020: exact sweep through the second cover layer

**Scope:** a conditional crossover theorem, not a proof of the official H2. No external submission or official Lean verification is claimed. Write $M=s+1$ for the forbidden matching size, so the star has $M-1$ centres. A vertex cover (also called a transversal) is a set meeting every hyperedge; it does not require different cover vertices for different edges.

## Theorem

Let $\mathcal F\subseteq\binom{[n]}r$ have no matching of size $M$, with $M\ge5$, $p=r-1\ge2$. Assume $\mathcal F$ has a vertex cover of size at most $M+1=s+2$. Put
$$
R=M+1,qquad N=n-R,quad C_1=\binom{N}{p},quad C_2=\binom{N}{p-1},qquad
\theta=\frac{C_2}{C_1}=\frac{p}{N-p+1}.
$$
If $N\ge Mp$, $M\theta\le1$, and
$$
\tag{G} \frac{(M-1)\theta}{2}\,M^{1/p}\ \ge\ \frac{M-1}{M}+\theta,
$$
then
$$
|\mathcal F|\le\binom nr-\binom{n-M+1}r.
$$
If additionally $N\ge Mp+1$, $M\theta<1$, and (G) is strict, equality holds only for a full $M-1$-centre star, with its centres contained in the chosen padded cover.

## Tight Hall classification

Pad a cover to a set $T$ of exactly $R$ vertices. Let $G_i$ be the number of missing edges with exactly $i$ vertices in $T$. A full star with $M-1=R-2$ centres in $T$ is the full family of sets meeting $T$ minus exactly $2C_1+C_2$ sets. These missing sets are the singleton completions for either of the two non-centres and the double completion using their pair. It suffices to prove $G_1+G_2\ge 2C_1+C_2$.

Take a uniformly distributed ordered list of pairwise disjoint $p$-sets $X_1,\ldots,X_M$ outside $T$. The $R\times M$ singleton matrix has entry 1 at $(v,j)$ iff $\{v\}\cup X_j\in\mathcal F$; let $D$ be its number of zeros. A matching saturating the columns would give $M$ disjoint edges. Hall's theorem therefore supplies a set of $q$ columns with at most $q-1$ adjacent rows and thus at least $q(M+2-q)$ zeros. In particular $D\ge M+1$. For $3\le q\le M-1$, the concave quadratic is at least $3(M-1)>2M$; the thresholds for $q=1,2,M$ are respectively $M+1,2M,2M$.

Write a *completion witness* as $(j,P)$, where $P\in\binom{T}{2}$ and the $M-1$ other columns can be matched bijectively to the rows of $T\setminus P$. Each witness forces $P\cup Y$ to be absent for **every** $Y\in\binom{X_j}{p-1}$: otherwise it is disjoint from the $M-1$ matched singleton completions.

- **Low-hole case $D\le 2M-1$.** Hall can only give $q=1$, hence an empty column $j$. Outside this column there are at most $M-2$ zeros. For each row pair $P$, the remaining $(M-1)\times (M-1)$ matrix therefore has a perfect matching: in a square $t\times t$ matrix Hall failure needs at least $u(t+1-u)\ge t$ zeros for some $1\le u\le t$. Thus every pair of rows is a completion witness at column $j$.
- **Exact case $D=2M$.** There are at least $M$ distinct completion witnesses. If Hall gives $q=M$, exactly two entire rows are zero and all other entries are 1; take those two rows for each of the $M$ omitted columns. If Hall gives $q=2$, the two deficient columns both have the same one adjacent row $v$, and all other columns are full; omit either deficient column and pick any pair not containing $v$, giving $2\binom{M}{2}$ witnesses. If Hall gives $q=1$, delete the empty column, leaving exactly $t=M-1$ zeros. A square $t\times t$ with at most $t$ zeros fails to match only when it has all $t$ zeros in a single row or column, since $u(t+1-u)>t$ for $1<u<t$. A row pair can therefore fail only if all the original $t$ zeros survive, aligned in one row or column. If they are all in one row, the $M$ pairs containing that row succeed; if they are all in one column, only the pair comprising the two originally allowed rows can fail. In the unaligned case every pair succeeds.

## Charging the low-hole case to the lower shadow

Let $H$ consist of the $(p-1)$-sets outside $T$ supporting **no** pair completion from $T$. Let $Z$ be the $p$-sets outside $T$ with all their $(p-1)$-subsets in $H$. Define the densities $h=|H|/C_2$ and $\delta=|Z|/C_1$. The low-hole event $B=\{D\le 2M-1\}$ has probability at most $\min(1,M\delta)$: the empty column identified above has its entire lower shadow in $H$, hence its stem is in $Z$; every sampled stem is individually uniform.

Independently conditional on the stems, choose each $Y_j$ uniformly from $\binom{X_j}{p-1}$. Write $L=\sum_j1_{Y_j\in H}$ and let $Q$ be the number of missing pair incidences $(j,P)$ with $Y_j\notin H$. We have
$$
D+\theta Q\ge 2M+M\theta-(M-1+M\theta)1_B-M\theta L.
$$
On $B$ the right side is at most $M+1$. For $D=2M$, choose any $M$ witnesses and discard those whose column has $Y_j\in H$; no more than $ML$ are discarded. For $D\ge2M+1$, the inequality follows from $M\theta\le1$.

Every $Y_j$ is marginally uniform outside $T$. Thus
$$
 \mathbb E D= M G_1/C_1,\quad \mathbb E Q=M(G_2/C_2-\binom R2 h),\quad \mathbb E L=Mh.
$$
Taking means and rearranging, using $\binom R2-M=M(M-1)/2$, gives
$$
G_1+G_2\ge 2C_1+C_2+C_1\left[
 \frac{M(M-1)}2\theta h-\left(\frac{M-1}{M}+\theta\right)\min(1,M\delta)
\right].
$$
We use the size form of Kruskal–Katona (the Lovász form, e.g. *Combinatorial Problems and Exercises*, 2nd ed., Ex. 13.31): if a nonempty $p$-uniform family has cardinality $\binom{x}{p}$ for real $x\ge p$, its lower shadow has size at least $\binom{x}{p-1}$. Here $\partial Z\subseteq H$ and $x\le N$. As $(x-i)/(N-i)$ is nonincreasing in $i$, the geometric mean of the first $p-1$ terms is at least that of all $p$ terms, so
$$
 h\ge \delta^\alpha,\qquad \alpha=(p-1)/p.
$$
This is also true when $Z$ is empty. For $0\le\delta\le1/M$, $\delta^\alpha\ge M^{1-\alpha}\delta$; for $1/M\le\delta$, $\delta^\alpha\ge M^{-\alpha}$. Consequently $h\ge M^{-\alpha}\min(1,M\delta)$; the square bracket is nonnegative by (G). This proves the bound.

### Strict-window equality

Equality implies $\delta=0$ (strict (G) otherwise yields a positive bracket) and then $h=0$ (its coefficient is positive). No stem can give the low-hole case, and no partition can have $D\ge2M+1$, as it would make the pointwise inequality strict when $M\theta<1$. All ordered stem lists therefore have $D=2M$.

For two $p$-sets differing in one vertex, there are $M-1$ pairwise disjoint common supplementary stems outside their union since $N\ge Mp+1$. Comparing the lists shows those two columns have equal zero counts, hence all singleton columns have a common zero count by connecting $p$-sets via single exchanges. The common count is 2. In each list Hall can now only give $q=M$, making every column's zero pair identical within that list. Using the same common supplementary stems shows the zero pair is identical for neighboring $p$-sets and hence for all. Let this global pair be $P$. For any $Y\in\binom{[n]\setminus T}{p-1}$, complete it to a $p$-set $X$ and choose $M-1$ disjoint stems outside $X$. Match them to the $M-1$ good rows; this forces $P\cup Y$ absent. Every edge that avoids the good rows is therefore absent (or disjoint from the cover), and equality forces all edges meeting those rows to be present.

## Exact Official-window benchmark and limitation

The [official TXT](https://lefttosolve.com/p/Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2/agent.txt) asks for an unconditional clique-or-star bound at $r\ge5,\ 41\le M\le300,\ n>rM,\ 2n<(3r-1)(M-1)$. At $(r,M,n)=(5,41,224)$, $p=4,N=182,\theta=4/179, M\theta=164/179<1$. Condition (G) becomes $\frac{80}{179}41^{1/4}>\frac{40}{41}+\frac4{179}$, or $820^{4}\cdot 41>1831^{4}$, by multiplying both sides by $41\cdot179/4$. The adjacent clique/star values are recorded by independent integer replay alongside their crossover; the $n=224$ star is larger. This theorem works entirely with the original graph, not a shifted representative or a change to the Lean statement.

A maximum matching gives a cover by taking its union, but this only bounds the cover by $r(M-1)$, not $M+1$. Strictly larger cover numbers occur within the official hypotheses: for the benchmark take $s-1=39$ disjoint single edges and one disjoint $K^{(5)}_9$; the complete component has matching number 1 (two disjoint five-edges would need ten vertices) and cover number 5 (removing four vertices still leaves a five-edge, and removing five hits all edges). Both numbers add over disjoint components, so the whole graph has matching number exactly $39+1=40$ and cover number $39+5=44>s+2=42$, on just $39\cdot 5+9=204$ used vertices, padded to 224. Thus the persistent obstruction is to cap the cover of a **hypothetical violating** graph, or treat the larger-cover case. The new condition genuinely reaches beyond cover $s+1$: take $s-2$ disjoint single $r$-edges and two disjoint complete $r$-graphs on $r+1$ points, with isolated vertices allowed. The matching number is $s$, cover number exactly $s+2$, and only $sr+2$ vertices are needed. This example is not offered as extremal, nor as an official submission.

### Comparison and replay scope

- Personal #284's local provenance gives the sufficient **unconditional** star cutoff $n=278$ at $(r,M)=(5,41)$. R20 improves it to $264$; R30's centered estimate is a further diagnostic of the earlier recurrence, with the exact small-rank bucket cutoff still $264$. Do not replace those by our **conditional** cutoff. The separate local board-charge stage gives an unconditional clique-side bound at $n=206$ through $209$ for this fixed pair.
- [The near-perfect preprint, Theorem 2.1](https://isitsolved.com/journal/2612.01477/explicit-finite-thresholds-for-the-near-perfect-erdos) treats the different close-to-clique window: its left side at $(5,41,224)$ is greater than $5\cdot 20/36>1$, so the hypothesis fails. [Wen–Lv](https://arxiv.org/html/2612.23585v1) and [Ling](https://arxiv.org/html/2612.27190v1) state large-parameter theorems with absolute cutoffs; their stated hypotheses alone do not certify the numerical benchmark. No priority claim is made for the conditional lemma.
- Exact integer replay evaluates the new cover gate on $n=209,\ldots,248$ at $(r,M)=(5,41)$ and at the first star-at-least-clique point for each $41\le M\le300$ with $r=5$ (260/260). These are checks of the **conditional** hypotheses, not counts of unconditional H2 proofs.
- Python tests the Hall matrix classifications using augmenting-path matching and the shadow charge with exact rational arithmetic. Lean 4.33.1 checks ten named arithmetic lemmas and the exact powered benchmark. No Lean theorem here states the entire cover result; the graph-theoretic Hall theorem, the analytic Lovász shadow form, expectation, and equality arguments remain written mathematics.
