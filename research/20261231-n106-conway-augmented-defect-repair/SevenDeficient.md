# The 689-edge case with at most three isolated deficient vertices

**Research-stage supplement, 2026-12-31.** Let $G$ be a packing on 99 vertices with $689$ edges, maximum degree at most $14$, and
$$ |N(u)\cap N(v)|+A_{uv}\le2\qquad (u\ne v). $$
Suppose exactly seven vertices $D$ have degree below $14$ and $G[D]$ has at most three isolated vertices. Then $G$ completes to the stated $(99,14,1,2)$ graph **by adding four edges only**. This extends case 2 of [Paper.md](Paper.md), which handled no isolated deficient vertices. It gives no input graph, does not prove existence of the Conway graph, and does not cover all seven- or eight-deficient packings.

## 1. Where ordinary defects can occur

Use $E=12I+2J-A^2-A$ and the commutator/row identities in [Paper.md, §2](Paper.md#2-defect-identities). Write $e_a=14-\deg(a)$ for $a\in D$ and $R=V\setminus D$. Since $\sum_D e_a=8$ and each of the seven summands is a positive integer, exactly one deficient vertex has $e_a=2$, all other deficits are $1$.

Set $W=\{x\in R:\exists y\in R,\ E_{xy}>0\}$, and $U=R\setminus W$. Suppose $W$ is nonempty. For $x\in W$ it is impossible to be adjacent to a vertex $z$ lying outside $S=D\cup\bigcup_{a\in D}N(a)$: the row of $E$ at such a $z$ is zero, so the commutator at $(z,y)$ gives $(AE)_{zy}=0$ for each ordinary $y$, and nonnegative entries would force $E_{xy}=0$.

Since $d(x)=14$, the seven sets
$$ N(x)\cap(\{a\}\cup N(a)) \quad(a\in D) $$
cover the fourteen neighbors of $x$; each has at most two elements by the codegree cap. Thus each has exactly two elements and the sets are pairwise disjoint. In particular $E_{xa}=0$ for every $a\in D$. Put $L_x=N(x)\cap D$. By the row sum of $E$, the nonzero ordinary residual implies $L_x\ne\varnothing$. Every $a\in L_x$ is isolated in $G[D]$: otherwise $a$ belongs to two of the displayed sets. Moreover each ordinary neighbor $y$ of $x$ lies in exactly one such set, so has **exactly one** neighbor in $D$.

Let $I$ be the actual set of isolated vertices in $G[D]$ and $I_*=\bigcup_{x\in W}L_x$. In general $I_*$ is only a subset of $I$; some isolated deficient vertices may never be adjacent to $W$. Write $r=|I_*|\le3$ under the hypothesis. Every neighbor of $x\in W$ lying in $D$ or $W$ belongs to one of the two-element covering sets indexed by $I_*$: this is immediate for $D$, and a neighbor in $W$ is ordinary with exactly one deficient neighbor, which then lies in $I_*$. Consequently
$$ d_U(x)=|N(x)\cap U|\ge14-2r\ge8.                                 \tag{I} $$

## 2. Two exterior inequalities

Write $P=E_{W,W}$, $Q=E_{U,D}$, $T=E_{D,D}$, $H=A_{W,U}$, $X=A_{W,D}$. The ordinary residual vanishes off $W\times W$, and $E_{W,D}=0$ as proved above. In particular $P$ is a symmetric nonnegative **integer** matrix with zero diagonal and row sum $e(L_x)=\sum_{a\in L_x}e_a>0$ at $x$.

In the commutator $AE-EA=2(\mathbf1\delta^\top-\delta\mathbf1^\top)$, the $W,U$ and $W,D$ blocks give respectively
$$
P H=XQ^\top,\qquad
H Q + X T-P X=2\mathbf1_W e^\top.                                   \tag{II}
$$
For the first identity, the only contribution to $(AE)_{W,U}$ is $XQ^\top$ and to $(EA)_{W,U}$ is $PH$. For the second, the zero $E_{W,D}$ block removes the term involving $A_{D,D}$, and the terms remaining are exactly those displayed. In particular, since $XT\ge0$,
$$
(HQ)_{xa}\le 2e_a+(PX)_{xa}\le 2e_a+e(L_x) \quad (x\in W,\ a\in D).  \tag{III}
$$

Take any $y\in U$ adjacent to $x\in W$. Write $s=H_{*,y}$ and $q=Q_{y,*}^\top$. They are nonnegative integer vectors, and $s_x=1$. By (II), $Ps=Xq$. Since row $x$ of $P$ has positive sum, by symmetry some $(Ps)_z\ge P_{zx}>0$ at a $P$-neighbor $z$ of $x$. Thus $q(L_z)>0$ and in particular $q$ is nonzero **on $I_*$**, not merely on $D$. If $P_{xz}>0$ and $L_x\cap L_z\ne\varnothing$, then $x,z$ cannot have a common ordinary neighbor: a shared deficient neighbor together with an ordinary one already gives score at least two, incompatible with $P_{xz}>0$. In particular, if every $P$-neighbor of $x$ meets $L_x$, then $(Ps)_x=0$, i.e. $q(L_x)=0$. Also if $|L_x\cap L_z|\ge2$ then $P_{xz}=0$ unconditionally.

These observations give three exclusion rules:

* **Whole active set.** If $L_x=I_*$, every $P$-neighbor meets $L_x$, so $q(I_*)=0$ for every $y\in N_U(x)$, contradicting the positive coordinate on $I_*$ and (I).
* **One-label complement with intersecting neighbors.** If $I_*\setminus L_x=\{a\}$ and all $P$-neighbors meet $L_x$, every $y\in N_U(x)$ must have $Q_{ya}\ge1$. Then (III) gives $d_U(x)\le 2e_a+e(L_x)\le 7<8$ (because $|L_x|\le2$, $e_a\le2$, $e(L_x)\le3$), contradiction. The same inequality holds if every $P$-neighbor of $x$ has exactly the singleton label $\{a\}$: for any such neighbor $z$, $q(L_z)>0$ then directly gives $Q_{ya}\ge1$. Merely containing a common label would not suffice.
* **Unit-deficit singleton.** If $L_z=\{a\}$ and $e_a=1$, then row $z$ of the integer matrix $P$ has a single nonzero entry, $P_{zx}=1$ for some $x$. Equation (II) in row $z$ forces $Q_{U,a}=H_{x,*}^\top$ at **all** exterior ordinary vertices, not just those neighboring $x$. Therefore $(HQ)_{xa}=d_U(x)$, and (III) gives $d_U(x)\le 2+e(L_x)\le2+(r+1)\le6<8$, contradiction.

## 3. The exhaustive small type split

Rules one and three forbid the full active label set and all singletons except possibly the uniquely doubled deficient vertex. If $r=1$ nothing remains; if $r=2$ at most one possible singleton remains, whose union cannot be the two-element active set.

Let $r=3$. If the doubled vertex is not in $I_*$, all remaining $L_x$ are two-element subsets; any two of them intersect. Rule two excludes each. If the doubled vertex is $a\in I_*$, write $I_*=\{a,b,c\}$. The possible types are
$$
\{a\},\quad\{b,c\},\quad\{a,b\},\quad\{a,c\}.
$$
The types $\{a,b\}$ and $\{a,c\}$ meet every remaining type; their complements are singletons, so rule two excludes them. If some $x$ has type $\{b,c\}$, its $P$-neighbors cannot have the same type since the common low-neighbor count would be two. Thus all its $P$-neighbors have type $\{a\}$. For every $y\in N_U(x)$, take any such neighbor $z$, giving $Q_{ya}=q(L_z)>0$. Now (III) gives $d_U(x)\le2e_a+e_b+e_c=6<8$. This excludes $\{b,c\}$ as well, leaving only $\{a\}$, which cannot have union $I_*$. The case split is complete. The only disjoint pair of types in the exceptional list is precisely $\{a\},\{b,c\}$, handled by the singleton-forced last argument.

Thus $W=\varnothing$, i.e. $E_{RR}=0$. By the private-neighbor count in [Paper.md, §4](Paper.md#4-consequences-for-the-conway-packing-geometry), a deficient vertex without a private ordinary neighbor has deficit at least $2$ when $|D|=7$. There is at most one such vertex. The augmented repair (unit rows plus the ones row) therefore gives an addition-only completion. As each vertex degree returns to $14$, exactly $\sum e/2=4$ edges are added.

## Checks and limitation

The Python independent type-rule audit enumerates every family of nonempty subsets whose union is the active $I_*$, with each possible position of the unique doubled vertex or no doubled vertex in $I_*$. The separate JavaScript script checks the direct type classification and integer margins after the whole-set and singleton exclusions. The counts per fixed weight assignment are 1, 5, and 109 families for active sizes 1, 2, and 3. This is **not** enumeration of Conway graphs. Four local Lean 4.33.1 Init arithmetic statements check the numerical bounds only. The block argument is paper mathematics. No claim is made about four, five or seven isolated deficient vertices, the eight-deficient branch, or dropping the maximum-degree assumption.
