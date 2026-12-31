# Augmented-rank repair of almost locally strongly regular graphs

**Research-stage paper.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31. This extends a completion mechanism, not a Conway 99-graph construction. The already-proved official 690–692-edge augmentation is prior work and is not counted as a result here.

## 1. Setting and the prior result

Let $G$ be a simple graph on $v$ vertices, with integral symmetric zero-diagonal adjacency matrix $A$. Fix positive integers $k,\mu$ with $k^2=\mu(v-1)$. Assume
$$
\deg(x)\le k,\qquad |N(x)\cap N(y)|+A_{xy}\le\mu \quad (x\ne y).
$$
These are the packing inequalities for target parameters $(v,k,\lambda=\mu-1,\mu)$. The target is a simple $k$-regular supergraph with equality in the off-diagonal inequality, unless an explicitly signed repair is stated. Write $D=\{x:\deg(x)<k\}$ and $R=V\setminus D$. Call vertices in $D$ deficient and the others ordinary. In Conway's case $(v,k,\mu)=(99,14,2)$.

The public [PR #34826](https://github.com/lefttosolve2/open-math-agents/pull/34826) (same augmentation content in [#156857](https://github.com/lefttosolve2/open-math-agents/pull/156857)) supplies the completion framework for Conway packings with 690–692 edges. Its [main proof](https://github.com/lefttosolve2/open-math-agents/blob/c2573f697359c4d4b400117010cb1e23ab1f97cb/proofs/Conway99Graph.conway99Graph.R1.H2.lean) already uses a nonnegative defect, a clean ordinary block, the defect commutator, and one ordinary neighbor private to each deficient vertex. The [split proofs in #186600](https://github.com/lefttosolve2/open-math-agents/pull/186600) reuse this for the separate edge counts; the exact 692-edge proof is already on main. No part of the old 690–692 result is claimed here as a new official solution. The new feature is replacing all those private witnesses by an **augmented lattice-rank condition**, which gives a unique possibly signed correction even in examples with numerous missing private witnesses, and proving new conditions under which that repair is monotone.

## 2. Defect identities

Put $\delta_x=k-\deg(x)$ and
$$
E=(k-\mu)I+\mu J-A^2-A.
$$
On the diagonal $E_{xx}=\delta_x$ because $(A^2)_{xx}=\deg(x)$ and $A_{xx}=0$. Off the diagonal $E_{xy}\ge0$ by the given cap. All entries are nonnegative. The numerical relation on the parameters gives $(k-\mu)+\mu v=k(k+1)$; hence, writing $\mathbf1$ for the all-ones vector,
$$
E\mathbf1=(k+1)\delta+A\delta,\qquad
AE-EA=\mu(\mathbf1\delta^\top-\delta\mathbf1^\top).                     \tag{1}
$$
For the row formula, use $A\mathbf1=k\mathbf1-\delta$ twice. For the commutator, only $\mu J$ can fail to commute with $A$, and $AJ=(k\mathbf1-\delta)\mathbf1^\top$, $JA=\mathbf1(k\mathbf1-\delta)^\top$.

We first assume the **ordinary block is clean**, meaning $E_{RR}=0$. Section 4 gives sufficient graph conditions. If $D$ is empty, (1) and $E\ge0$ already force $E=0$. Otherwise write
$$
A=\begin{pmatrix}C&X\\X^\top&B\end{pmatrix},\quad
E=\begin{pmatrix}0&Q\\Q^\top&T\end{pmatrix},\quad
\delta=\binom{0}{e}.
$$
Here all row/column subscripts $R,D$ refer to this fixed partition, and $B$ denotes the deficient adjacency block, not the completed graph. A private ordinary neighbor of $a\in D$ is an ordinary vertex adjacent to $a$ and to no other point of $D$; its row in $X$ equals the coordinate vector at $a$.

## 3. Augment by the degree equation before solving

**Theorem.** Assume $E_{RR}=0$ and the augmented matrix
$$
\widehat X=\binom{X}{\mathbf1_D^\top}
$$
has full column rank over $\mathbb R$. Then there is a unique real symmetric correction $M$ in the $D\times D$ block that changes the matrix to
$$ A'=\begin{pmatrix}C&X\\X^\top&B+M\end{pmatrix},\qquad
A'\mathbf1=k\mathbf1,\quad (A')^2+A'=(k-\mu)I+\mu J.                  \tag{2}
$$
In fact $\widehat X M=\widehat Q$ where $\widehat Q=\binom{Q}{e^\top}$. If the rows of $\widehat X$ span $\mathbb Z^{|D|}$ as an integer lattice, in particular if some full-size row submatrix has determinant $\pm1$, then $M$ is integral and $A'$ is the adjacency matrix of a simple graph with the desired parameters. The new edges have $M_{ab}=1$ only where $B_{ab}=0$; a deletion is possible only where $B_{ab}=1$ and has $M_{ab}=-1$. If every edge of $G[D]$ has at least one endpoint with a private ordinary neighbor, then this is a **supergraph** repair, with no deletion.

**Proof.** The ordinary–ordinary block of the commutator gives $XQ^\top=QX^\top$. The ordinary rows of the row equation give $Q\mathbf1_D=Xe$. Thus the *augmented* matrices satisfy
$$
\widehat X\widehat Q^\top=\widehat Q\widehat X^\top.                   \tag{3}
$$
If $w$ is perpendicular to the columns of $\widehat X$, then $\widehat X\widehat Q^\top w=0$; full column rank gives $\widehat Q^\top w=0$. The columns of $\widehat Q$ therefore lie in the column space of $\widehat X$, and there is a unique $M$ with $\widehat Q=\widehat X M$. Equation (3) now reads $\widehat X(M^\top-M)\widehat X^\top=0$; a left inverse and its transpose give symmetry. The added row consequently gives $M\mathbf1_D=e$ as well as $\mathbf1_D^\top M=e^\top$. None of this requires $X$ alone to have full column rank.

The off-diagonal $R,D$ defect entry is
$$ Q=\mu J_{R,D}-CX-XB-X.                                              \tag{4} $$
The $R,D$ block of the commutator in (1) is $CQ+XT-QB=\mu\mathbf1_R e^\top$. Substitute $Q=XM$ and (4):
$$
CQ=(CX)M
   =\mu\mathbf1_R e^\top-X(M+B+I)M,
$$
so
$$
X F=0,\qquad F=T-(M^2+BM+MB+M).
$$
It would not be valid to cancel $X$ here. Instead, the deficient row equation is
$$ T\mathbf1_D+Q^\top\mathbf1_R=(k+1)e+B e. $$
As $X^\top\mathbf1_R=k\mathbf1_D-e-B\mathbf1_D$, this becomes
$$
T\mathbf1_D=e+B e+M e+M B\mathbf1_D
          =(M^2+BM+MB+M)\mathbf1_D.
$$
Thus $F\mathbf1_D=0$. By symmetry of $T,M,B$, also $\mathbf1_D^\top F=0$. Now $\widehat X F=0$, so full augmented rank gives $F=0$. This is the missing last equation when plain rank fails.

Adding $M$ to $B$ changes the ordinary–ordinary defect by zero, the ordinary–deficient defect by $-XM=-Q$, and the deficient block by $-(M^2+BM+MB+M)=-T$. The degrees increase by exactly $e$ on $D$ and nowhere else. This proves (2). Conversely, any solution of (2) with the same $C,X$ must obey $XM=Q$ and $M\mathbf1_D=e$, so symmetry forces its augmented equation, and it is the same $M$.

The integer lattice hypothesis expresses each coordinate row vector as an integer combination of rows of $\widehat X$. Since $\widehat Q$ is integral, the corresponding rows of $M$ are integral. To force simplicity, use $T_{aa}=e_a$ and $\sum_b M_{ab}=e_a$:
$$
0=M_{aa}^2+\sum_{b\ne a} M_{ab}(M_{ab}-1+2B_{ab}).                    \tag{5}
$$
For $B_{ab}=0$ the term is $m(m-1)\ge0$ for every integer $m$; for $B_{ab}=1$ it is $m(m+1)\ge0$ for every integer $m$. Equation (5) thus gives $M_{aa}=0$ and $B_{ab}+M_{ab}\in\{0,1\}$. **Nonnegativity of $M$ was not assumed.** If $a$ has an ordinary private neighbor, the corresponding row of $Q=XM$ is exactly the $a$th row of $M$, so it is nonnegative since $E\ge0$. Symmetry gives nonnegativity of every entry incident to a private column. Under the stated endpoint condition, no old internal edge can be deleted. $\square$

Any degree-$k$ completion by adding edges to $G$ necessarily leaves ordinary vertices unchanged. Thus if the unique correction is genuinely signed, there is **no monotone completion**, not merely failure of a particular chosen algorithm.

**One missing private witness.** If all but at most one deficient vertex have private ordinary neighbors, the corresponding unit rows, completed by the all-ones row if necessary, give a full-size determinant $\pm1$. Every pair of distinct deficient vertices contains a privately witnessed endpoint, so all off-diagonal entries of $M$ are nonnegative. The augmentation can even cover an exceptional deficient vertex with **no ordinary neighbor at all**.

**Up to three missing witnesses.** More generally if at most three deficient vertices lack private neighbors, full augmented rank alone implies an integral correction. Use the existing unit rows to eliminate their coordinates from all other rows. The remaining binary rows together with the restricted all-ones row span dimension $s\le3$. Extend that ones row to a basis from the row set. When $s=2$ or $3$, any nonconstant additional binary row is either a unit row or the complement of a unit row. Subtracting the ones row and changing a sign as needed makes it a unit row. Independence forces the resulting unit rows distinct; thus the augmented row lattice has a unimodular basis built from those rows. If in addition the at most three exceptional vertices are independent in $G[D]$, every old internal edge has a private endpoint and this integral repair is monotone.

## 4. Consequences for the Conway packing geometry

For an ordinary vertex $x$ the number of its neighbors in $\{a\}\cup N(a)$, $a\in D$, equals $A_{xa}+|N(x)\cap N(a)|\le\mu$. Set $S=D\cup\bigcup_{a\in D}N(a)$ and $Z=V\setminus S$. For $z\in Z$ there is no degree deficiency at $z$ or its neighbors, so $E_{z,*}=0$ by the row equation and nonnegativity. Equation (1) at row $z$ and an ordinary column $y$ then gives
$$0=(AE)_{zy}=\sum_{w\in N(z)} E_{wy}.$$
Consequently an ordinary vertex adjacent to some $z\in Z$ has zero residual in every ordinary column. In particular if $k>\mu|D|$, every ordinary vertex has such a neighbor, since at most $\mu|D|$ of its neighbors lie in $S$. This direct argument for the clean ordinary block is part of the existing small-deficit method.

There is also a useful **equality boundary** at $k=\mu |D|$. If an ordinary vertex $x$ has a positive residual in some ordinary column, it has no neighbor in $Z$. Its $k$ neighbors are then covered by the sets $N(x)\cap(\{a\}\cup N(a))$, $a\in D$, each of size at most $\mu$. Equality forces every set to have size $\mu$ and the sets to be pairwise disjoint. The size condition implies $E_{xa}=0$ for every $a\in D$. The row formula and its positive ordinary residual require $x$ to have at least one neighbor $a\in D$. Every such neighbor $a$ belongs to its own covering set. If $a$ had a neighbor $b\in D\setminus\{a\}$, it would also belong to the set indexed by $b$, violating disjointness. Thus any positive ordinary row at the equality boundary can touch only **isolated vertices of the deficient induced graph**. In particular, if $G[D]$ has no isolated vertex, the ordinary block is still clean.

For a deficient vertex $a$, apply the same union bound to the *other* $|D|-1$ deficient vertices. If $\deg(a)>\mu(|D|-1)$, some neighbor of $a$ avoids all their closed neighborhoods. It is ordinary (it is not $a$ because the graph is simple), and is private to $a$.

Now take $k=14,\mu=2,v=99$, write $d=|D|$ and $\Delta=\sum_{a\in D}e_a=1386-2|E(G)|$; the cap $\deg\le14$ remains a hypothesis. A deficient vertex without a private neighbor must have
$$e_a\ge16-2d.$$
For $d\le6$, two exceptions would give $\Delta\ge 2(16-2d)+(d-2)=30-3d\ge12$. (If $d=1$ there cannot be two exceptions.) Hence all of the following cases complete by **adding edges only** to the original graph:

1. **At most six deficient vertices and $\Delta\le10$.** The block is clean, at most one private witness can fail, and the augmented theorem applies. This includes, beyond the known 690–692-edge window, 689- and 688-edge packings with the stated support and maximum-degree condition.
2. **Exactly seven deficient vertices, $\Delta=8$, and no isolated vertex in $G[D]$.** The equality-boundary argument makes the block clean. Two failures of private witnesses would force $2+2+5=9$ degree deficiency, so once again there is at most one. This gives an additional 689-edge branch.
3. **More general degree patterns.** With $d\le6$, the clean block and unit-row augmentation work whenever all but at most one vertex obey $e_a\le15-2d$, without a separate bound on $\Delta$. The lattice rank theorem gives further data-dependent tests, including the at-most-three-witness criterion above.

These are conditional completion statements only. They do not give a qualifying 688/689-edge input, do not remove the maximum degree assumption at those edge counts, and do not assert that all near packings of those sizes complete. The existence branch of Conway's question is not solved.

## 5. Real examples distinguishing the rank conditions

The following examples use other parameter sets to test the matrix theorem. **Neither is a Conway-99 construction.** In each example only edges between the listed deficient vertices were changed, so the ordinary block is clean: the rows of $A$ indexed by ordinary vertices and their entries in $A^2$ against other ordinary rows have not changed.

### 5.1 A zero incidence column forced by the added row

Use the Petersen graph with vertices the two-element subsets of $\{0,1,2,3,4\}$ in lexicographic order, adjacent iff disjoint. Each vertex has degree $3$. For distinct vertices, their common neighbors are the two-element subsets avoiding the union, so codegree is $0$ for edges and $1$ for nonedges. Delete the three edges incident with vertex $0$. The deficient indices are $0,7,8,9$. The incidence column at $0$ is zero and rows at $1,2,3$ are unit rows for the other three columns (respectively $9,8,7$). Adding the ones row gives a $4\times4$ determinant of absolute value $1$; the unaugmented rank is $3$. The repair adds the three missing edges. Thus a condition requiring plain full rank or a private witness at every deficient vertex does not capture this actual packing.

### 5.2 A signed repair really can be necessary

Use the standard Hoffman–Singleton model on $(s,i,j)$ with $s\in\{0,1\}$ and $i,j\in\mathbb Z_5$, index $25s+5i+j$. Within a fixed $s,i$, the third coordinate takes steps $\pm1$ for $s=0$, steps $\pm2$ for $s=1$. A cross edge from $(0,i,j)$ to $(1,p,q)$ occurs when $q=j+ip\bmod5$. The parameters are $(50,7,0,1)$: two within-fibre neighbors plus five cross neighbors gives degree $7$. Two vertices in the same fibre have only the common neighbors of the five-cycle; different fibres of the same type have exactly one cross common neighbor by a nonzero linear coefficient over $\mathbb Z_5$. For a cross pair the residue $q-j-ip$ is zero on edges (giving no common neighbor); when it is nonzero, exactly one of the $\pm1$, $\pm2$ options gives one common neighbor. This verifies the starting graph directly.

Let $a=0$, $b=2$, $x=4$. Keep $ax$; delete all other original edges through $a$, and all original edges through $b$. Add $ab$, an original nonedge. There are thirteen deletions and one addition, leaving $163$ edges. This remains a codegree packing: after the deletions $b$ is isolated and $a$ has only $x$ as neighbor; adding $ab$ creates only the new two-edge path from $b$ to $x$, with no common-neighbor prior at $b$, and creates no triangle. The deficient indices, in sorted order, are
$$ 0,1,2,3,25,27,30,32,35,37,40,42,45,47. $$
Select ordinary rows $4,5,6,7,8,9,10,11,12,13,26,28,29$ of $X$ in that order and append the ones row. The resulting integer determinant is $1$ (the independent exact determinant code and the row inputs are provided). The $b=2$ column of $X$ is zero, so the ranks are indeed $13$ and $14$. The original Hoffman–Singleton matrix is a valid same-block repair. By uniqueness the recovered correction must restore exactly the thirteen removed edges **and delete the added edge $(0,2)$**. Because all ordinary degrees are saturated, any monotone completion would have to keep the same ordinary blocks, so no such completion exists. This is an actual boundary to claiming that augmented full rank and integrality alone force an edge-addition-only repair.

## Appendix. Independent short spectral proof of the already-known two-deficit case

For historical comparison only, take a Conway packing with $\Delta=2$. The clean block holds. A single deficient point $a$ with deficit $2$ is impossible: it has degree $12$, so at an ordinary neighbor the entire residual row would be supported in column $a$ and have sum $2$, whereas an adjacent-column deficit is at most $1$. There are therefore two points $z,t$ of deficit $1$. Put $a=A_{zt}$. Summing the ordinary cross residuals via the ordinary rows gives $26-2a$; via the deficient rows it gives $28+2a-2E_{zt}$. Thus $E_{zt}=1+2a$. If $a=1$ this contradicts the cap on an adjacent residual; hence $z,t$ are nonadjacent, with exactly one common neighbor.

Add $zt$ to get an adjacency matrix $L$ with all degrees $14$ (do not yet assume its codegree caps). Put $w=e_z-e_t$, $b=Aw$. The new residual is $E'=w h^\top+h w^\top$, where $h$ is supported at ordinary exclusive neighbors of $z,t$ and each coordinate is either zero or the corresponding coordinate of $b$. Indeed a common neighbor of both has each old residual $1$ in those two columns, a neighbor of neither has both $0$, and an exclusive neighbor has a total residual of $1$ divided as nonnegative integers between the two columns. The entry changes upon addition precisely by the other endpoint's adjacency, producing the stated signed form. The ordinary block and the $z,t$ block both have zero new residual.

Since $L$ is regular, $L$ commutes with $J$ and hence with $E'$. If $h\ne0$, the image of $E'$ is $\operatorname{span}(w,h)$, invariant under $L$. As $Lw=b-w$ and $b,h$ are supported outside $z,t$, this forces $b$ to be proportional to $h$; a nonzero coordinate where they agree makes $h=b$. The squared norms are $\|w\|^2=2$, $\|b\|^2=24$. Symmetry and commutation give $Lb=12w-b$: the $w$ coefficient is $\langle Lw,b\rangle/2=12$, and comparison of $LE'w$ with $E'Lw$ gives the $b$ coefficient $-1$. The trace of $L$ on that two-dimensional span is therefore $-2$. The all-ones direction has eigenvalue $14$ and is perpendicular to that span. On the remaining $96$ dimensions, $E'=J=0$, so $L^2+L=12I$ and the eigenvalues are $3$ or $-4$. If the multiplicity of $3$ there is $t$, zero full trace requires $14-2+3t-4(96-t)=0$, i.e. $t=372/7$, a contradiction. Hence $h=0$, $E'=0$ and the edge addition works. This alternate proof reproduces the **already-solved** 692-edge result; it is not an official submission or a separate research-stage result.

## Evidence

Python recovers the repair by exact rational elimination using only the damaged graph, then independently compares it with the known model. JavaScript constructs both graphs separately, uses integer Bareiss determinants on the named rows and directly checks every pair, all repair equations, and which edges are deleted. Rank-inconclusive finite tests are not failures of the underlying graphs to complete. Lean 4.33.1 checks the square-gap/list forcing and deficit arithmetic in six actual Init declarations. The block proof, spectral comparison and graph theorem are still paper arguments, not Lean formalizations. The official and related-work checks are recorded in [Preflight.md](Preflight.md).
