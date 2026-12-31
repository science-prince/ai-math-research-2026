# Balanced rooted amalgamation for cyclic tree differences

**Research-stage paper.** dot + GPT-6.2 Sol (max), Wider, 2026-12-31. This proves a constructive subfamily of Kotzig's conjecture, not the unrestricted conjecture, not a complete solution of the official leaf, and not an OMA-checked submission.

## 1. Setup and provenance

For an abelian group $G$ of order $2e+1$, call a labeling of an $e$-edge tree a **full dart-difference labeling** if it is injective on vertices and its differences $L(v)-L(u)$ for both directed darts of every edge run exactly once through $G\setminus\{0\}$. When $G=\mathbb Z_{2e+1}$, this is a $\rho$-labeling in the convention relevant here: the cyclic lengths of the undirected edges are exactly $1,\ldots,e$. Giving one signed representative per edge would not suffice without checking that its negative also occurs exactly once.

The difference-to-decomposition implication is direct. For every ordered distinct pair $(a,b)$ in the complete graph on $G$, choose the unique base dart whose difference is $b-a$. There is precisely one translation taking its first label to $a$, hence its second to $b$. Reversing the pair reverses the base dart and leaves the translation unchanged. Thus the $|G|$ translates of the base tree partition the undirected edges. In the cyclic case this is exactly the classical cyclic Rosa construction; for noncyclic $G$ it means a decomposition regular under the additive translations of $G$, not necessarily a cyclic decomposition.

The permutation theorem used below is **Marshall Hall Jr., A combinatorial problem on abelian groups**, Proc. Amer. Math. Soc. **3** (1952), 584–587, [DOI 10.1090/S0002-9939-1952-0050579-7](https://doi.org/10.1090/S0002-9939-1952-0050579-7). Precisely: for a finite additive abelian group $A$, a multiset $D$ of exactly $|A|$ elements, with repetitions allowed, is $\{\!\{j-\pi(j):j\in A\}\!\}$ for a permutation $\pi$ of $A$ if and only if its sum in $A$ is zero. Necessity is obtained by summation. The common plus-sign version assigns the entries $d_j$ by a permutation so $j+d_j$ runs through $A$; replace $D$ by $-D$ to get the displayed version. This is not an application of the marriage criterion to distinct representatives. See also the explicit Hall formulation in [Hou–Hu–Wang, Theorem 2.1](https://borowiecki.dev/pdf/2612.18393) and [del Lungo–Marini–Mori, Theorem 3.1](https://www.sciencedirect.com/science/article/pii/S0012365X08004123). Hall's theorem is an input, not a contribution of this note.

## 2. Cyclic balanced assembly

**Theorem.** Let $S$ be an $m$-edge tree with a $\rho$-labeling $b:V(S)\to\mathbb Z_M$, $M=2m+1$. Let $(T,o)$ be a rooted $n$-edge tree with a $\rho$-labeling $x:V(T)\to\mathbb Z_N$, $N=2n+1$, where $m,n\ge1$. Suppose nonnegative integers $(k_v)_{v\in V(S)}$ satisfy
$$\sum_v k_v=M,\qquad \sum_v k_v b(v)=0\text{ in }\mathbb Z_M.$$
At each $v$ identify the roots of $k_v$ otherwise disjoint copies of $T$ with $v$, keeping $S$ and all module edges. The result is a tree with $e=m+Mn=(NM-1)/2$ edges and has a $\rho$-labeling in $\mathbb Z_{NM}$. No coprimality of $M,N$ is required.

**Proof.** Attachments by one vertex preserve connectedness and acyclicity. Translate $x$ so that $x(o)=0$, and always take its representatives in $[0,N)$. Hall gives a permutation $\pi:\mathbb Z_M\to\mathbb Z_M$ with displacement multiset containing $b(v)$ exactly $k_v$ times. The sheet indexed by $j$ attaches at the unique skeleton vertex $r(j)$ with $b(r(j))=j-\pi(j)$. This realizes the prescribed counts, and is the precise role of the congruence.

For each nonroot vertex $w$ of $T$, put $\sigma(w)=1$ on the bipartition side opposite $o$ and $2$ on the side of $o$. In particular every root neighbor has coefficient $1$, and along a nonroot edge the two coefficients differ by $\pm1$. Set
$$ L(v)=N b(v) \quad(v\in S),\qquad
L(j,w)=x(w)+N\sigma(w)j \pmod{NM}\quad(w\ne o). $$
Here the root in sheet $j$ is **the actual skeleton vertex $r(j)$** with label $N b(r(j))$, not a new point labeled by a sheet coordinate. Several occurrences of the same root are precisely the intended identifications. All skeleton labels have low coordinate zero; every nonroot low coordinate is nonzero. Distinct module types $w$ (vertices of this reference module) have distinct $x(w)$, and for a fixed $w$, multiplication by $\sigma(w)\in\{1,2\}$ is invertible in $\mathbb Z_M$ because $M$ is odd. Thus no other two vertices collide. A representative for a high coordinate may be chosen arbitrarily: changing it by $M$ changes the integer label by a multiple of $NM$.

For each fixed dart $a\to w$ of $T$, let $d$ be its unique nonzero difference modulo $N$, represented in $\{1,\ldots,N-1\}$. The integer difference of the chosen low coordinates is exactly
$$x(w)-x(a)=d+Nc,\qquad c=\begin{cases}0 & x(w)>x(a),\\-1&x(w)<x(a).\end{cases}$$
In sheet $j$ the lifted difference is $d+N(c+\Delta_j)$, where $\Delta_j$ is one of
$$ (\sigma(w)-\sigma(a))j=\pm j \quad\text{(internal)},\qquad
j-b(r(j))=\pi(j) \quad\text{(out of the root)},\qquad
-\pi(j) \quad\text{(into the root)}. $$
Each map $j\mapsto c+\Delta_j$ is a permutation of $\mathbb Z_M$. For fixed $d$, the map $h\mapsto d+Nh$ identifies $\mathbb Z_M$ with the entire low-$d$ fibre in $\mathbb Z_{NM}$: two high coordinates have the same lift exactly if $NM$ divides $N(h-h')$, equivalently $M$ divides $h-h'$. No inverse of $N$ modulo $NM$ is taken. Although low coordinates repeat across sheets and an unreduced integer difference can be negative, the carry $c$ is fixed within this dart family; the single representative $d$ identifies a unique module dart because $x$ is a **full dart** labeling. Thus the high digits fill every nonzero low fibre once, with no collision with another dart family. Skeleton darts have low coordinate $0$ and high coordinates exactly $\mathbb Z_M\setminus\{0\}$, by the assumption on $b$. This fills all nonzero residues exactly once. $\square$

The balance condition is invariant under translating $b$ by $s$ because the change in its sum is $Ms=0$. It is a necessary and sufficient condition for the displacement schedule, **not** for labelability of an arbitrarily assembled output. If there is a smallest counterexample to Kotzig, it cannot be a balanced assembly of two strictly smaller trees as above with compatible root loads for any available skeleton label; this is only a structural exclusion.

### A directly routable three-site family

Assume $m\ge2$ and $b(V(S))=\{0,\ldots,m\}$, for example from a conventional graceful labeling. For any integer $0\le q\le\lfloor M/3\rfloor$, choose $q$ disjoint consecutive triples in the ordering $0,m,2m,\ldots,(M-1)m$ modulo $M$ (these positions are distinct). Within each triple take the permutation mapping each entry to its predecessor, cyclically. The three values of $j-\pi(j)$ are $-2m=1$, $m$, $m$ modulo $M$. Fix all remaining positions. Consequently loads $(k_0,k_1,k_m)=(M-3q,q,2q)$, with all other loads zero, do not require an algorithm to find the Hall permutation. Here the subscripts refer to the skeleton labels, not to arbitrary vertex names.

## 3. Heterogeneous $\alpha$-compatible modules

Keep the same skeleton and balance. At each sheet use a potentially different rooted $n$-edge tree $T_j$; they need not be pairwise isomorphic. Suppose each comes with an $\alpha$-labeling on all of $\{0,\ldots,n\}$, rooted at its vertex labeled $0$. Require the **same dividing threshold** $a$ (each edge joins a label $\le a$ to a label $>a$) and **the same set of labels of the neighbors of the root**. These compatibility conditions are additional; arbitrary unrelated $\alpha$-labelings are not claimed to work.

Use coefficient $1$ for $x>a$ and $2$ for nonzero $x\le a$. For each nonzero label $x$ this coefficient is sheet-independent, ensuring vertex injectivity as before. For each fixed $t\in\{1,\dots,n\}$, the dart whose ordinary difference is $+t$ always goes from the low side to the high side. It is a root dart (in every sheet) exactly if $t$ is in the common root-neighbor set, since the root label is $0$ and each absolute difference occurs once. A positive dart has carry $0$ with high variation $\pi(j)$ or $-j$, respectively. Its negative dart has low residue $N-t$, carry $-1$, and high variation $-\pi(j)$ or $+j$, respectively. Thus the high permutation for each low residue is again common even though the endpoints may vary from one sheet to another. The same fibre proof applies. The output has a $\rho$-labeling; this does **not** prove it $\alpha$-labeled or graceful.

For example, let the two modules on vertices named by their labels $0,\ldots,4$ have edge sets
$$
\{23,13,14,04\},\qquad \{23,24,14,04\}.
$$
The first is a path; the second has a degree-$3$ vertex. They share threshold $2$ and root-neighbor set $\{4\}$. Put nine modules (one type at even $j$, the other at odd $j$) on the four-edge skeleton path labeled $0,4,1,3,2$. The preceding routing with $q=2$ gives loads $k_0=3,k_1=2,k_4=4$; in the order $j=0,\ldots,8$ the permutation is $[8,1,7,2,0,5,6,3,4]$. The graph has $40$ edges and maximum degree $6$; its skeleton path by itself gives diameter at least $4$, so it is not a path, star, or double star. This is an actual mixed example intersecting the official $>10$-vertex, max-degree-$\ge4$ branch, not a counting assertion about all such trees.

A second example does not require an $\alpha$-labeling of the modules as supplied. Take the seven-edge skeleton path labeled $0,7,1,6,2,5,3,4$ and the module with rooted vertex $0$ and edges
$$
01,02,03,14,25,26,67.
$$
Its label list is $(0,2,14,12,8,4,6,10)$ in $\mathbb Z_{15}$. These vertex labels are $2$ times an ordinary graceful certificate modulo $15$, but are not normalized as conventional $\alpha$-labels. In the cyclic construction $N=M=15$ and $q=4$, so $k_0=3,k_1=4,k_7=8$ and all other loads are zero. The resulting $112$-edge, $113$-vertex tree has maximum degree $26$ and a cyclic decomposition of $K_{225}$. In these two examples the verification counts all $3240$ and $25200$ complete-graph edges, not only a selected set of translations.

## 4. The split condition is unnecessary in the abelian setup

The common-module construction also works for a short exact sequence of finite abelian groups of odd order
$$0\longrightarrow A \xrightarrow{i} C \xrightarrow{p} B\longrightarrow 0.$$
Now give $S$ a full dart-difference labeling in $A$, give $T$ one in $B$, take $j\in A$, $\sum k_v=|A|$ and $\sum k_v b(v)=0$ in $A$. Take any set section $s:B\to C$ with $s(0)=0$, and write the labels as $i(b(v))$ on the skeleton and $s(x(w))+i(\sigma(w)j)$ at nonroots. Choose $r(j)$ by Hall as before; doubling is an automorphism of the odd-order group $A$. Projection to $B$ separates the roots and the low coordinates. For a fixed module dart with difference $d$ in $B$, replace its integer carry by the unique fixed element $c\in A$ satisfying
$$i(c)=s(x(w))-s(x(a))-s(d).$$
The right side belongs to the kernel of $p$, and $\Delta_j$ is unchanged. Every fibre gives $s(d)+i(A)$, with the kernel fibre supplied by $S$. This gives a $C$-translation decomposition, not a cyclic Kotzig certificate when $C$ is noncyclic. No section homomorphism is used. In the cyclic case $i(h)=Nh$, $p(z)=z\bmod N$, and the preceding mixed-radix calculation is precisely this proof with least representatives.

A concrete noncyclic, nonsplit audit is $A=\mathbb Z_3^2$, $B=\mathbb Z_9$, $C=\mathbb Z_{27}\times\mathbb Z_3$ with $i(a,b)=(9a,b)$ and projection onto the first coordinate modulo $9$. A lift of $1\in B$ has first coordinate $1$ modulo $9$ and ninth multiple equal to $9$ modulo $27$; thus no homomorphic section exists. Label the four-edge skeleton path $(0,0),(0,1),(1,0),(0,2),(1,2)$ and use nine copies of the first module in Section 3. Attach the three sheets $j$ with first coordinate $0$ at $(0,1)$ and the other six at $(0,0)$; the displacement permutation subtracts $(0,1)$ on that first coset and fixes the others. The independent translation audit verifies every one of the $3240$ edges.

## 5. An exact count of labelled loads

For a skeleton labeled by the whole interval $0,\ldots,m$, let $C_{M,r}$ be the number of load vectors indexed by these labels, with $\sum k_a=M$ and $\sum a k_a=r\bmod M$. In particular $C_{M,0}$ counts exactly the routable load vectors. Put $c_d(r)=\sum_{1\le t\le d,\ (t,d)=1}\exp(-2\pi i t r/d)$ (a Ramanujan sum). Then
$$
C_{M,r}=\frac1M\sum_{d\mid M} c_d(r)
 \binom{(3(M/d)-1)/2}{M/d}.
$$
For $r=0$ this uses $c_d(0)=\varphi(d)$. For a prime $M$ the zero-residue count is $(\binom{M+m}{M}+M-1)/M$ and every other count is $(\binom{M+m}{M}-1)/M$. These are labeled load counts, not a count of unlabeled isomorphism types or of distinct output labelings.

To prove the formula, filter the residue by averaging $\omega^{-r}[z^M]\prod_{a=0}^m(1-z\omega^a)^{-1}$ over all $M$th roots $\omega$. For $\omega$ of exact order $d\mid M$, put $k=M/d$. Both $d$ and $k$ are odd, and $m=d(k-1)/2+(d-1)/2$. The blocks of $d$ consecutive exponents each give $(1-z^d)^{-1}$. The remaining block of residues $0,\ldots,(d-1)/2$ contributes $P(z)/(1-z^d)$ where $P(z)=\prod_{a=(d+1)/2}^{d-1}(1-z\omega^a)$ has degree $(d-1)/2<d$ and constant term $1$. Since $M$ is a multiple of $d$, only the constant term of $P$ contributes to $[z^M]P(z)(1-z^d)^{-(k+1)/2}$, giving $\binom{(3k-1)/2}{k}$. Summing the filter phases at each order proves the formula. In particular $C_{M,0}>C_{M,r}$ for $r\ne0$ when $M>1$: each $c_d(r)$ is real and at most $\varphi(d)$ by conjugate pairing and the triangle inequality, and for $d=M$ the term for $t=1$ has real part strictly less than $1$.

The standard root-of-unity filter is not new; the formula is included as an exact consequence for the assembly's load condition. From $M=1,3,5,7,9,11,13,15$ the zero-residue counts are $1,2,5,18,81,398,2088,11374$. The Python check compares every residue rather than only the preferred one.

## 6. Limit of the construction

The balance condition must not be read as necessary for the output tree to admit a $\rho$-labeling. For skeleton edge $01$ with labels $0,1$ in $\mathbb Z_3$, attach two rooted length-two paths to endpoint $0$ and one to endpoint $1$. The intended load sum is nonzero modulo $3$ for any injective skeleton labeling (it is the difference of the two endpoint labels). Yet the tree with edges $01,02,23,04,45,16,67$ has an ordinary graceful label list $(0,2,5,4,7,1,6,3)$, so admits the desired cyclic decomposition too. This example is a counterexample to a **necessity extrapolation**, not to Kotzig.

Nor does reduction of an arbitrary successful output label recover smaller module certificates. Attach all three length-two modules to the same endpoint of the skeleton edge and give the labeled branch paths $(0,1,5)$, $(0,2,14)$ and $(0,10,4)$, with skeleton leaf $7$. In $\mathbb Z_{15}$ the seven cyclic edge lengths are $1,4,2,3,5,6,7$. Modulo $5$ the first and third module paths repeat a vertex label, while the second has both forward differences $2$. This shows why arbitrary output certificates cannot simply be projected to solve unrelated module cases; each module here is still separately labelable.

## 7. Related work and scope

* The classical baseline is [Rosa's valuation equivalence, described with primary references by Barrientos–Minion](https://dergipark.org.tr/en/pub/fujma/article/563563). Their 2019 construction gives $\rho$-labelings for arbitrary pending leaves on a graceful host and also treats pendant $P_3$ and other specific families; in particular the leaf-only situation with a graceful host is not a novelty here. Their [2016 article](https://www.ejgta.org/index.php/ejgta/article/view/132) repackages $\alpha$-labeled trees into $\rho$-labeled forests and builds related specific families.
* Ordinary graceful attachment, coalescence and heterogeneous replacement already exist. See [Mavronicolas–Michael, Theorems 2.3, 3.4 and 3.6](https://www.cs.ucy.ac.cy/~mavronic/pdf/GRACEFUL.pdf): these use graceful consistency and handle, for example, one root of a smaller tree at each host vertex in their extended $\Delta$ construction, or all roots identified in the extended Attachment construction. [Sethuraman–Ragukumar 2017](https://doi.org/10.1016/j.akcej.2017.01.004), §2.1, joins modules by one new edge between successive components and gives a stronger $\alpha$ output for that different assembly. General vertex-amalgamation and folding results are also discussed in [Gallian's 2026 survey](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf). This note does not claim that assembling labelable trees or using compatible modules is itself new. The specific bridge here is a zero-sum routing of nonuniform loads through Hall displacements, with arbitrary $\rho$ certificates on the two cyclic factors and a product-order signed difference proof that also works for nonsplit extensions.
* The late-2026 large-order gracefulness preprints [Folz](https://github.com/Altifina-Dev/graceful-tree-lean) and [Long v4](https://hexagonmath.org/2612.09063v4) concern different large-order hypotheses. The present note does not invoke them, assert novel existence in a range they cover, or claim priority across all labeling literature. The modular routing explicitly gives certificates at the small product orders above too.
* The live checked OMA target was §H2 of the last split (see [Preflight.md](Preflight.md)). Its arbitrary large branched trees need not have the balanced structure proved here. Only the stated families are proved. The noncyclic group example is a separate extension and not directly in that OMA leaf.

## 8. Verification

`audit.py` exhausts small Hall-displacement sets ($M=1,3,5,7,9$), uses independent integer dynamic programming for all residues for all odd $M\le41$, and checks the cyclic fixtures via signed darts, low fibres and connectivity. `audit.js` separately enumerates weak compositions for small sizes and verifies the three assemblies by counting **every translated edge** rather than comparing only signed differences. `Arithmetic.lean` checks four general digit/arithmetic lemmas and five finite statements for the mixed $81$-case with actual Lean 4.33.1 `Init`. None of these certificates formalizes Hall, the abstract tree construction, the root-of-unity count, or the whole official theorem. Exact commands/logs and the latest official state are included with the archive.
