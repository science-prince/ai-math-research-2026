# A facial exchange for orientable triangular embeddings of Johnson graphs

**Research note, 2026-12-14.** The finite witnesses in this directory stand alone. At the time of this original note, only the order-eight instance had been checked in Lean, using its own finite dart representation. See the December 15 addendum at the end for four independently replayable certificates. The general arguments are ordinary mathematics, not an official Left to Solve submission. No priority assertion is made.

## 1. Results and their precise scope

Write $J(n,t)$ for the graph of $t$-subsets of an $n$-set, adjacent when they differ by one exchange; complementation interchanges $t$ and $n-t$. Put

$$
 v=\binom nt,\qquad e=\frac{t(n-t)v}{2},\qquad
 L(n,t)=1-\frac v2+\frac e6.
$$

We use the **orientable** genus $g$. For the connected simple graphs of minimum degree at least two considered here, $g\ge L$. Indeed, a minimum-genus embedding may be taken cellular by capping the boundary components of a regular neighbourhood. A face has length at least three: length one would require a loop, length two would require a parallel edge or an immediate return along the same edge at a vertex of degree one. Thus $3f\le 2e$, and Euler's formula gives the bound. Equality without rounding follows from an orientable triangular embedding.

Let $Q=\{4,8,32,128,512,2048,8192\}$. The constructions below prove:

1. For each $q\in Q$,
   $$
   g(L(K_q))=g(J(q,2))=\frac{(q+1)(q-3)(q-4)}{12}.
   $$
   Here $L(K_q)$ denotes a line graph, not the numerical Euler bound.
2. Fix $q\in Q$, $t=q-2$ and $n\ge q$ with $n\equiv q\pmod{12}$. If there is a Steiner system $S(t,q,n)$, then **$g(J(n,t))=L(n,t)$**. For each fixed $t$ above this includes infinitely many $n$, with the qualification “sufficiently large” for the design-existence theorem in §5. In particular
   $$
      g(J(n,6))=1+\frac{n-7}{2}\binom n6
   $$
   for all sufficiently large $n\equiv 8\pmod {12}$ with $n\bmod5\in\{0,3,4\}$ and $n\bmod7\in\{1,2,3,4,5\}$.
3. For these same **fixed** $t$ and any fixed $\delta>0$, as $n\to\infty$ through **all** integers,
   $$
      0\le g(J(n,t))-L(n,t)=O_{t,\delta}(n^{t-1/2+\delta}).
   $$
   When $n\equiv q\pmod{12}$, the error is $O_t(n^{t-1})$, even if the exact design divisibilities fail. No uniformity in $t$ is meant. For $t=2$ the all-integer statement is an $O_{\delta}(n^{3/2+\delta})$ error.

These are special families for [the original MathOverflow question](https://mathoverflow.net/questions/106746/what-is-the-genus-of-a-johnson-graph). They neither solve nor refute [the registered all-parameter Lean theorem](https://lefttosolve.com/p/mo-106746) or either of its two open reduction leaves. A counterexample to a different statement in print is discussed in §6.

## 2. The local operation and the case of eight points

On a set $B$ of $q$ letters, denote an unordered pair by $ij$. A dart runs from $ij$ to $ik$, where $i,j,k$ are distinct. Choose an alternating sign $\tau(i,j,k)$: cyclic permutations preserve it; transpositions negate it. Orient the triangle on $ij,ik,jk$ so that $ij\to ik$ occurs if and only if $\tau(i,j,k)=+$. These **old** triangles, one per triple, use exactly one direction of every edge of $J(q,2)$.

For each fixed $i$, decompose the positive arcs $ij\to ik$ into oriented **star** triangles $ij,ik,i\ell$. Their union gives a new grouping of exactly the same darts. At $ij$, a star triangle centred at $i$ through $ij$ matches the labels $k$ and $\ell$ of its two other corners. This defines a perfect matching $M_i$ on $B\setminus\{i,j\}$, and likewise $M_j$. The required property is that their union, counting multiplicities, is **one alternating cycle**. We prove in §4 why this suffices.

**Eight letters by hand.** Use $\mathbb F_8=\mathbb F_2[T]/(T^3+T+1)$ and let $\alpha=T$. Set

$$
 \tau(i,j,k)=+ \quad\Longleftrightarrow\quad
 (k-i)/(j-i)\in\{\alpha,\alpha^2,\alpha^4\}.
$$

Writing $r=(k-i)/(j-i)$, interchanging $j,k$ sends $r$ to $1/r$; interchanging $i,j$ sends it to $1+r$. Both swap the two sign classes (the positive residues in polynomial bit notation are $2,4,6$). Use star triangles given by
$$
 (j-i)^{-1}+(k-i)^{-1}+(\ell-i)^{-1}=0.
$$
Any two distinct star neighbours determine a unique different third. If $r$ is positive, the following two ratios in cyclic order are $1/(1+r)$ and $(1+r)/r$, also positive. This gives the required orientations. The construction is invariant under $x\mapsto ax+b$ with $a\ne0$, so normalize $i=0,j=1$. The two matchings are $x\mapsto x/(1+x)$ and $x\mapsto1/x$. They share no edge: a common mate would give $x^2+x+1=0$, impossible in a multiplicative group of order seven. Two edge-disjoint perfect matchings on six letters form a single alternating six-cycle (each component must have even size at least four).

For $q=4$, order $B$ and use the sign of the permutation $(i,j,k,\ell)$ where $\ell$ is the remaining letter. Each star is a directed triangle. The two matches on the remaining pair are parallel edges, a connected alternating two-cycle.

## 3. Compact certificates for larger orders

For each $q>4$ in the displayed list use $\mathbb F_q$ of characteristic two with generator $\alpha$ and let $m=q-1$. The file named d followed by the order and .txt starts with $q$ and the polynomial modulus in binary coefficient notation. The verifier multiplies by $T$ and checks that its powers run through **all** $q-1$ nonzero residue classes before returning to one. Every nonzero residue is therefore a unit, proving both the field and generator properties.

The remaining rows are ordered triples $(u,v,w)$ of nonzero residues modulo $m$. Write $X=\{1,\ldots,m-1\}$, $C(x)=\log_\alpha(1+\alpha^x)$, and $R$ for the set of entries. The test is:

- Each row sums to zero modulo $m$; all entries are different, with $R$ and $-R$ partitioning $X$.
- $C(R)=X\setminus R$. Thus $\tau(i,j,k)=+$ iff $\log_\alpha((k-i)/(j-i))\in R$ is alternating by the two swaps in §2.
- Each row prescribes the three matching edges $(u,-w),(v,-u),(w,-v)$ of $M$ on $X$. The matchings $M$ and $CMC$ give a single cycle, checked by alternating them from one starting label for $q-2$ steps and requiring every label exactly once followed by the starting label.

To see why these tests suffice, for each $i$, each row and every $d\in\mathbb Z/m$ take the directed star triangle with other endpoints

$$
 i+\alpha^d,\quad i+\alpha^{d+u},\quad i+\alpha^{d+u+v}.
$$

The logarithms of its three successive ratios are $u,v,w$. Each positive dart occurs exactly once: its ratio identifies a row and position uniquely, and its first endpoint then fixes the shift $d$. At the normalized vertex $01$ the three ways to place the endpoint $1$ give precisely $(u,-w),(v,-u),(w,-v)$. Exchanging $0$ with $1$ is translation by $1$ and conjugates the matching by $C$. All other ordered pairs reduce to this one by affine changes of coordinates, since scaling just shifts $d$. This is why the ratio test is exhaustive, including for $q=8192$; it is not a random sample of vertices.

For example $q=32$ uses modulus $T^5+T^2+1$ and only five rows:

    4 15 12
    8 14  9
    3 21  7
    6 30 26
    2 11 18

The small orders $8$ and $32$ are also fully expanded from the rows by the verifier. In order eight the row $(1,4,2)$ recovers exactly the reciprocal construction of §2.

## 4. From local exchange to a surface

Consider a collection of $q$-sets, called blocks, on $n$ letters, with **at most one block through any $t$-set**, $t=q-2$. For each $(t-1)$-set $A$ put a complete graph on the vertices $A\cup\{x\}$ with $x\notin A$. Its order is $s=n-t+1$. These cliques partition the edges of $J(n,t)$: the intersection of the two endpoints identifies the unique core $A$.

Give every clique an oriented cellular rotation. For each block $B$ containing $A$, mark a facial triangle in that clique, assigning its three vertices to the three extensions of $A$ by $B\setminus A$. This is possible whenever the clique has sufficiently many **vertex-disjoint** facial triangles: the triples $B\setminus A$ are themselves disjoint as $B$ varies, by the packing property. Assign each triple in either required cyclic order by choosing its labels, then label unused vertices bijectively. Labels in distinct cliques are assigned independently, prior to identifying the copies of each Johnson vertex.

Inside $B$, identify a $t$-set with its omitted pair in $B$. The marked triangles are exactly the old triangles of §2, one for every $B\setminus A$; choose their orientations according to that section. Replace all of them by the star triangles. This preserves the complete list of directed edges and the number of faces. Unmarked faces are left unchanged.

Here is the essential link check. At a covered vertex with omitted pair $ij$, the $t$ core cliques through it are indexed by $k\in B\setminus\{i,j\}$ via $A=B\setminus\{i,j,k\}$. Each of the $t$ old neighbour rotations loses exactly one transition, at its marked face. It becomes a path from the old outgoing neighbour to the old incoming neighbour, visiting every neighbour in that clique once. The two ends correspond to $ik$ and $jk$ in some order. A new corner at star $i$ joins two such paths by $M_i$; a corner at star $j$ uses $M_j$. The compressed undirected link is their connected alternating cycle. Because the same directed edges were preserved, every path has precisely one successor and one predecessor. The resulting link is therefore a **single directed cycle**, not just a collection of cycles.

If every $t$-set is covered, these links are the rotations of the claimed map. Equivalently, glue oriented face polygons along opposite darts: the connected links make every vertex neighbourhood a disc and the opposite boundary orientations give an orientable surface. Connectedness follows by exchanging letters one at a time. If all clique faces were triangular, so are all final faces.

For $n=q$, use the one block $B$ and a copy of $K_3$ per core, marking one of the two faces. The final faces are all star triangles and all reversals of the old triangles. Complementing identifies $J(q,q-2)$ with $J(q,2)$. The numbers are:

| $q$ | vertices | edges | triangles | genus |
|---:|---:|---:|---:|---:|
| 4 | 6 | 12 | 8 | 0 |
| 8 | 28 | 168 | 112 | 15 |
| 32 | 496 | 14,880 | 9,920 | 2,233 |
| 128 | 8,128 | 1,024,128 | 682,752 | 166,625 |
| 512 | 130,816 | 66,716,160 | 44,477,440 | 11,053,953 |
| 2,048 | 2,096,128 | 4,288,677,888 | 2,859,118,592 | 713,731,585 |
| 8,192 | 33,550,336 | 274,777,251,840 | 183,184,834,560 | 45,779,433,473 |

For incomplete packings, each uncovered vertex has $t$ separate rotations. Merge them by $t-1$ swaps of successors, always selecting darts in distinct current cycles at that vertex. This preserves the tails of rotation darts, leaves other links unchanged, and changes the face permutation by a transposition, costing at most one face per swap. If $U$ vertices were uncovered and the initial clique maps had total excess $D=\sum_F(|F|-3)$, then
$$
  g(J(n,t))\le L(n,t)+D/6+(t-1)U/2.
$$
Indeed, the initial total face count is $(2e-D)/3$, the exchanges keep it, and at most $(t-1)U$ faces are lost.

## 5. Parallel faces, designs and the quantitative bound

**Parallel faces in order $12a+3$.** We need more than merely the complete-graph genus formula. For $a\ge 1$ we use the index-three construction as described by [Gross and Tucker, §6, the residue-three case](https://msp.org/pjm/1974/55-2/pjm-v55-n2-p08-s.pdf#page=9): for $m=4a+1$, the Youngs construction gives the triangular map of $K_{3m}$ as a component of a voltage cover of a three-vertex map. The full cover has three isomorphic components; each component is an unbranched $m$-sheeted cover with three vertex fibres of size $m$. There are $m(3m-1)$ triangular faces but only $3m(m-1)$ within-fibre darts. A triangle failing to meet the three fibres uses at least one such dart, so some triangle meets all three fibres. Its projection has a corner at each base vertex exactly once. Its $m$ lifts in the component meet each vertex exactly once, giving a parallel class of facial triangles. For $a=0$ take a face of $K_3$.

With $n\equiv q\pmod {12}$ we have $s\equiv3\pmod {12}$. A complete design $S(t,q,n)$ supplies exactly $s/3$ marks per core: its blocks through that core partition the extensions into triples. Applying §4 proves the second claim whenever the design exists.

For fixed $t=q-2$, the necessary divisibilities for such a design are
$$
 \binom{q-j}{t-j}\ \Big|\ \binom{n-j}{t-j}\qquad(0\le j<t).
$$
They are sufficient for all sufficiently large $n$ by [Keevash's design-existence theorem](https://arxiv.org/abs/1401.3665). They hold on an entire progression $n\equiv q\pmod P$, where
$$
 P=\operatorname{lcm}\left(12,\ (t-j)!\binom{q-j}{t-j}:0\le j<t\right).
$$
Indeed each falling-factorial numerator at $n$ is congruent to the one at $q$ modulo the corresponding factor of $P$, so division by $(t-j)!$ gives the required divisibility. For $q=4$ the stronger existence statement for **every** $n\equiv4\pmod{12}$ follows from [Hanani, Ray-Chaudhuri and Wilson](https://doi.org/10.1016/0012-365X(72)90091-X).

For $q=8$, $P=20160$. On $n\equiv 8\pmod{12}$ the simultaneous tests are exactly the mod-5 and mod-7 tests in §1. One short proof: the six divisors in order are $28,21,15,10,6,3$. The fifth-power falling product starting with $n-1$ must contain a multiple of seven, and the third-power product starting with $n-3$ must contain a multiple of five, yielding precisely the stated restrictions. Conversely these multiples also suffice for the preceding longer products wherever those primes are needed. The six-term product from $n$ has at least six factors of two, since $4$ divides $n$ and $n-4$, one of them is divisible by $8$, and $n-2$ is even; removing $6!$ leaves the required two. The three- and two-term products starting at $n-3$ and $n-4$ each include $n-4$, divisible by four. Finally $n-2$ and $n-5$ are both divisible by three, so the five- and four-term products starting at $n-1$ and $n-2$ each have the needed extra factor of three after removing the factorial; $n-5$ supplies it directly in the last two tests. This also gives 15 classes modulo 420, verified independently through a full period by fano.py. The small admissible integers are **not** all certified as actual designs.

**Almost-complete coverage for arbitrary $n$.** Take $N\ge n$ least in the above progression. For large $n$, $N-n<P$ and a design exists on $N$ points. Discard all blocks using an extra point. There are $O_t(n^{t-1})$ discarded blocks: each extra point occurs in $\binom{N-1}{t-1}/\binom{q-1}{t-1}$ blocks, and $P$ depends only on $t$. Each block contains only $\binom qt$ possible $t$-sets. Thus $U=O_t(n^{t-1})$ before matching the blocks to facial triangles. When $n\equiv q\pmod{12}$ the parallel classes suffice, proving the stronger claimed error in that case with $D=0$.

For arbitrary residues take in each clique a minimum-genus embedding of $K_s$. By [Ringel and Youngs](https://doi.org/10.1073/pnas.60.2.438), its genus is $\lceil(s-3)(s-4)/12\rceil$ for $s\ge3$. Its total facial excess is
$$
 6\left\lceil (s-3)(s-4)/12 \right\rceil -(s-3)(s-4)/2\le 5.
$$
The total length of nontriangular faces is at most $20$, since $\ell\le4(\ell-3)$ for $\ell\ge4$. The triangular faces, with the underlying three vertices as hyperedges, are therefore a 3-uniform hypergraph on $s$ points of degrees between $s-1-20$ and $s-1$, and codegrees at most two, as each graph edge has two darts.

Apply [Gould and Kelly, Theorem 1.4](https://arxiv.org/pdf/2511.11375#page=4) with $k=2$, degree scale $d=s-1$, regularity error $20/d$, both codegree bounds two, and $B=\sqrt{d/2}$. There is no higher-codegree condition for $k=2$, and $B\le d/20$ eventually. Choose the theorem's sufficiently small positive parameter $\gamma$ smaller than $\delta$. It gives a matching leaving at most $s B^{-1+\gamma}(\log d)^A=O_\delta(s^{1/2+\delta})$ points for fixed $A$. Thus the number of facial triangles short of $s/3$ per core is at most $O_\delta(s^{1/2+\delta})$. In each core drop as many of the still-present blocks through it as needed to fit the matching; dropping a block cannot hurt any other core. There are $\binom n{t-1}$ cores, so at the end $U=O_{t,\delta}(n^{t-1/2+\delta})$. Also $D\le5\binom n{t-1}$. The estimate in §4 finishes the proof.

## 6. Check against a printed equality condition

[Su and Huang, Hacet. J. Math. Stat. 53 (2024), p. 1076, Lemma 1.3(1)](https://dergipark.org.tr/en/download/article-file/2974382#page=2) ([DOI](https://doi.org/10.15672/hujms.1256413)) print a lower bound for the orientable genus of $L(K_n)$, and characterize equality by the four residue classes $0,3,4,7$ modulo $12$. The inequality itself is not challenged. For $n=8$ its right side is $\lceil9\cdot5\cdot4/12\rceil=15$, and §2–4 or the explicit rotation table gives exactly 15, although the residue is 8. Thus the **necessity direction as printed** fails. Every other listed $q>4$ supplies another instance of the same discrepancy. We do not attribute this wording to earlier authors, infer a consequence for the ring classification, or claim to be the first to notice it.

## 7. Verification boundaries

- In rotation8.txt, each two-digit label denotes an unordered pair; a row gives its cyclic list of neighbours. On an incoming dart $y\to x$, continue from $x$ to the successor of $y$ in that row. The no-field check in verify.py computes all faces this way and compares them with faces8.txt. For example $01\to02\to07\to01$ is one face.
- K8Rotation.lean uses the bijection $(i,j,k)\leftrightarrow(ij\to ik)$ for pairwise distinct $i,j,k$ in $0,\ldots,7$. The shared letter is unique; the other two letters determine the order of the endpoints. Reversal swaps $j,k$. For the witness the positive darts turn along star triangles and the negative ones along the retained ordinary triangles. The rotation on outgoing darts is face-successor after reversal. The tables of reciprocals and sign masks are merely a compact way to name this permutation; no field theorem is assumed by the certificate.
- Rotation requires a self-map of each tail fibre from whose every start every other element is reachable. On a nonempty finite fibre this is precisely one cycle. Cellular checks closure of each listed positive-length walk and an exact permutation of the dart list; each dart occurs exactly once, so a walk cannot repeat a shorter orbit. Realizes uses the Euler equation. Tri41.minimum proves attainment at 15 **and** the universal lower bound over these maps. Tri41.inverse also checks a two-sided inverse for the witness. Tri41.eight adds the numerical residue check. The translations from this concrete encoding to graph terminology and to the printed sentence are explained here, not formalized as a Mathlib equivalence.
- For $q>8$ the proof uses the finite row checks and the arguments above, not a Lean kernel claim. For $q\ge128$ the verifier exhausts the normalized ratios, not the full graph. All infinite-family statements additionally rely on the cited existence results.

### How the rows were found (not needed for verification)

On exponents, the two involutions $x\mapsto-x$ and $C$ split the labels into orbits of six for these field sizes: inversion, translation by one and conjugate involutions have no fixed ratio outside zero and one, and an order-three fixed point would require $r^2+r+1=0$. Choose one of the two alternating sign classes per orbit. Search for an exact cover of the positive exponents by distinct zero-sum triples, then test the two cyclic orders of each chosen row in combinations until the matching test succeeds. This is a search heuristic, not an existence argument for unlisted field sizes.

For order 8192 it helped to search first modulo Frobenius $x\mapsto2x$ on exponents. For each orbit representative triple, include all 13 simultaneous doubles. The initial lifted matching had 13 components; changing individual row orientations, now no longer enforcing Frobenius invariance, joined them into one. The final verifier needs no trust in that search or its intermediate claims: the complete 1,365 rows are provided and checked directly.


## Addendum: four independently checked finite triangulations (2026-12-15)

[Standalone Lean 4.33.1 rotation archive](Johnson41-finite-rotation-15-25-56-105.zip) additionally gives explicit triangular drawings of J(n,2) at n=8,9,11,13, proving exact orientable genera 15,25,56,105 respectively with the Euler lower bound. The n=8 check is an independent replication of the original instance, not a new value. The n=11 and n=13 rotations preserve the full cyclic translation. Lean checks the combinatorial certificate; the standard rotation-system correspondence supplies its topological interpretation. No claims of priority or of resolving either general reduction leaf. SHA-256 `b5e83e3db1905b18d5be2d02277d278e009c37556cf6bb5e519ec580965f2da0`.
