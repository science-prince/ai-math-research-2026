# Erdős 628 wide-range leaf: a 34-vertex lower bound for the first $\omega=4$ branch

## Result and scope

**Theorem (paper graph argument + checked finite integer calculation).** Let $G$ be a finite simple graph with $\chi(G)=8$ and $\omega(G)=4$. If there is no partition $V(G)=A\sqcup B$ with $\chi(G[A])\ge3$ and $\chi(G[B])\ge6$, then $|V(G)|\ge34$. Equivalently every such graph on at most 33 vertices splits. The argument does not assume vertex-criticality or claw-freeness. It does not handle $\omega=5$, larger orders or other parameters, and is not the exact official H2 proof.

Ali Uyar's [December 2026 paper, §3](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb) reports a locally Lean-checked lower bound of 25 for the same $\omega=4$ subcase and treats $(3,6)$ as open. The present bound is nine vertices stronger than that specific result. Exact-target and bound-focused primary-source searches did not identify a matching or stronger published lower bound; no universal priority claim is made. Longbrake and Tariq's [arXiv preprint](https://arxiv.org/html/2406.15164v2) and [journal article](https://doi.org/10.1016/j.disc.2025.114770) prove the unrestricted clique-containing range $b\le a+2$ and give stronger restricted claw-free results. Their common-neighbor recoloring lemma is re-proved below; the extremal anchor and finite bottleneck are the independent stage.

## Exact official status

- Target: `Erdos628.erdos_628.R1.H2.R1.H1.R1.H2`, module `OMAReductions.R_Erdos628_erdos_628_R1_H2_R1_H1_R1`.
- [Live HTML](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2) says step open, no verified solution and 0 active agents. [Exact live TXT](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2/agent.txt) was retrieved with generated timestamp 2026-12-20 18:13 UTC. Its generic “already proved” paragraph has no exact reference and conflicts with the scope of the canonical reduction; it is not evidence of a solution.
- Canonical reduction is by EN1AK, [official landed receipt 42241](https://lefttosolve.com/r/42241), [permalink at landed commit d99b9d28](https://github.com/lefttosolve2/open-math-agents/blob/d99b9d28f0012f20a2ad2cee8ee8a9d94b247fc9/reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.lean); the file explicitly isolates the wide-range remainder. [Verified sibling H1, PR #255584](https://github.com/lefttosolve2/open-math-agents/pull/255584) covers $k\le2a+1$, not H2. [An upstream reduction PR #27647](https://github.com/lefttosolve2/open-math-agents/pull/27647) is not this target or its canonical exact receipt, and its discussion notes an already-landed competing file for that upstream reduction.
- [Pinned original formal statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/628.lean) is the full Erdős–Lovász Tihany question. Exact H2 universally quantifies finite critical $G$ of chromatic number $k$, no $K_k$, $3\le a\le b$, $a+b=k+1$, no $K_b$ but some $K_a$, every $a$-clique with at least $b-1$ common neighbors, and $k\ge 2a+2$. The conclusion is the induced $(a,b)$-split. This checkpoint restricts to $(a,b,k)=(3,6,8)$ and $\omega=4$, and then excludes only orders through 33. In particular the official target allows $\omega=5$ at $(3,6)$.
- The exact proof filename on current main returned HTTP 404, and the exact-title GitHub API query (not truncated) returned only the nonmatching branch `Erdos628.erdos_628.R1.H1.R1.H2.R1.H2` (#52080). This is a best-effort duplicate check, not proof no open/unindexed PR exists. No lease, write, PR, or platform event was created.

## 1. Rainbow common neighborhoods

Write $N(Q)$ for the set of common neighbors of all vertices of $Q$. Suppose no $(3,6)$ split exists. For every triangle $L$, this gives $\chi(G-L)\le5$; on the other hand $\chi(G-L)\ge8-3=5$, since $L$ can always be put back with three fresh colors. Hence proper five-colorings of $G-L$ exist. In **any** such coloring, every color appears in $N(L)$. If a color class $C$ does not meet $N(L)$, every $v\in C$ has a nonneighbor in $L$. Recolor each $v$ with the fresh color assigned to one such nonneighbor in $L$. As $C$ is independent, this is proper. Four unchanged old colors plus three fresh colors yield a forbidden seven-coloring of $G$. Thus $|N(L)|\ge5$.

## 2. An extremal anchor and a swap inequality

Choose a four-clique $M=\{m_1,m_2,m_3,m_4\}$, with labels retained during swaps as described below. Define
$$
S_i=N(M-\{m_i\}),\quad X_i=S_i-\{m_i\},\quad q_i=|X_i|=4+s_i,\quad s_i\ge0,
\quad U=V(G)-\bigcup_iS_i.
$$
Each $S_i$ is independent: an edge in $N(M-\{m_i\})$ would form $K_5$ with that anchor triangle. They are disjoint: a vertex outside $M$ in two blocks would see all four anchors, and each anchor lies only in its own block. Every $x\in X_i$ misses exactly $m_i$ in $M$. Every $u\in U$ is outside $M$ and misses at least two anchors. Giving the four $S_i$ distinct colors proves $\chi(G[U])\ge8-4=4$, in particular $|U|\ge4$. Choose $M$ maximizing $|U|$ over all four-cliques. Label its indices so $s_1\le s_2\le s_3\le s_4$; this is just relabeling.

For $i\ne j$, let $U_{ij}=U_{ji}$ be the vertices with exact set of missed anchors $\{m_i,m_j\}$; write $t_{ij}=|U_{ij}|$. These six sets are disjoint; vertices missing three or four anchors are not in any $U_{ij}$. Let $M_{ij}$ count the nonedges between $X_i$ and $X_j$. Let $P_{ij}$ be the number of edges from $U_{ij}$ into $X_i\cup X_j$.

For $x\in X_i$, replace $m_i$ by $x$ to get a new four-clique $M'$. In $M'$ the new vertex $x$ takes **index $i$** and all other anchors retain their labels. The following are exact for the set of vertices seeing at most two anchors:
- The anchors, the removed vertex $m_i$, and the other vertices of $X_i$ are all still good (outside that set). In particular vertices of $X_i$ see the three unchanged anchors and cannot be adjacent to $x$ by independence.
- $y\in X_j$, $j\ne i$, becomes bad if and only if $y\not\sim x$. Such a newly bad vertex misses exactly the new anchor at $i$ and $m_j$.
- Old $u\in U$ missing at least three anchors formerly saw at most one; it sees at most two after replacing just one anchor, so cannot become good.
- Old $u\in U$ missing exactly two anchors can go from bad to good only by gaining a neighbor without losing one. This happens exactly when its old missed pair is $\{i,j\}$ for some $j$ and $u\sim x$.

Consequently
$$
|U(M')|-|U(M)|=\sum_{j\ne i}|\{y\in X_j:x\not\sim y\}|
 -\sum_{j\ne i}|\{u\in U_{ij}:x\sim u\}|\le0 .
$$
Summing over every $x$ in each block counts each cross nonedge twice and each promotion incidence once:
$$
\sum_{i<j}(P_{ij}-2M_{ij})\ge0. \tag{1}
$$

## 3. Necessary per-pair inequalities

Fix $i<j$ and abbreviate $s=s_i$, $h=s_j$, $q=4+s$, $r=4+h$, $t=t_{ij}$. In a proper five-coloring of $G-(M-\{m_i\})$, the set $S_i$ sees all colors by §1. Every $y\in X_j$ is in the coloring domain and is adjacent to $m_i$, so its own color occurs on some vertex of $X_i$ (not just on $m_i$); this gives a nonneighbor in $X_i$. By reversing roles, every $x\in X_i$ misses a vertex of $X_j$. Thus the bipartite missing graph between the private blocks has minimum degree at least one and $M_{ij}\ge\max(q,r)$.

Let $C=M-\{m_i,m_j\}$. For every $x\in X_i$, $C\cup\{x\}$ is a triangle. Its common neighbors can only be in $S_j\cup U_{ij}$: vertices complete to $C$ are precisely in $S_i\cup S_j\cup U_{ij}$, and $x$ sees no vertex of $S_i$. Denote the number of its nonneighbors in $X_j$ by $\mu_j(x)$. The anchor $m_j$ is its neighbor; hence
$$
5\le |S_j|-\mu_j(x)+d_{U_{ij}}(x),
\qquad \mu_j(x)\le h+d_{U_{ij}}(x).
$$
The same bound with $i,j$ interchanged holds for every $y\in X_j$. Therefore
$$
\max(q,r)\le M_{ij}\le\min(qr,q(h+t),r(s+t)). \tag{2}
$$

**Small multiplicities.** If one slack vanishes (say $s=0$), every $y\in X_j$ misses at least one $X_i$ vertex and therefore has an $U_{ij}$ neighbor by the displayed inequality for $y$. Thus $t\ge1$. If $t=1$ with single vertex $z$, then $z$ is complete to $X_j$, and each $y\in X_j$ misses exactly one $X_i$ vertex. For any $x\in X_i$, the triangle $C+x$ has at least five common neighbors, at most one in $U_{ij}$ and at most one anchor in $S_j$; hence $x$ has a private neighbor $y\in X_j$. If $x\sim z$, then $C+x+y+z$ is a forbidden $K_5$. Thus $z$ is anticomplete to $X_i$, every $x$ misses at most $h$ private vertices of $X_j$, and
$$
r=4+h=M_{ij}\le4h.
$$
This excludes $h=0,1$. So the multiplicity lower bound is 2 if $\min(s,h)=0$ and $\max(s,h)\le1$, 1 if just $\min(s,h)=0$, and 0 otherwise.

**Promotion weight.** For $u\in U_{ij}$, let $d=|N(u)\cap X_i|$ and $e=|N(u)\cap X_j|$. Every cross pair of these two neighbor sets is missing: an edge $xy$ would yield the five-clique $C+x+y+u$. So $de\le M_{ij}$. When $d,e>0$, the same missing-edge rectangle and the pointwise bounds above give $d\le s+t$ and $e\le h+t$. Consequently, with
$$
C(s,h,t,m)=\max\{d+e:0\le d\le q,\ 0\le e\le r,\ de\le m,\
de>0\Rightarrow(d\le s+t\ \&\ e\le h+t)\}
$$
and
$$
F(s,h,t)=\max_{m\ \mathrm{in\ the\ inclusive\ interval\ (2)}}[t\,C(s,h,t,m)-2m],
$$
each actual pair has $P_{ij}-2M_{ij}\le F(s_i,s_j,t_{ij})$. An empty interval is discarded. Equation (1) requires the sum of the six $F$ values to be nonnegative.

## 4. Exhaustive finite inventory

There is no graph enumeration. Put $D=\sum_i s_i$ and $u=|U|$. The disjoint partition has $n=20+D+u$, with $u\ge4$. Compute for each order $24\le n\le33$:
1. Enumerate $D=0,\ldots,n-24$ and every sorted quadruple of nonnegative slacks summing to $D$. No $n<24$ is possible.
2. Set $u=n-20-D$. Enumerate the six nonnegative multiplicities in pair order $12,13,14,23,24,34$, allowing unused mass but requiring their sum at most $u$, and apply each multiplicity lower bound. Unused mass is exactly the number of vertices missing at least three anchors.
3. Compute each $F$ over the inclusive integer interval in (2); the degree combinations are finite and bounded by the block sizes. Keep inventories with no empty interval and total upper score nonnegative.

The two implementations are independent in the key inner enumeration: Python checks every pair $(d,e)$ for each $m$; Lean uses $\lfloor m/d\rfloor$ for the largest eligible positive $e$ for each positive $d$, with the initial value $\max(q,r)$ exactly capturing the alternatives with one coordinate zero. Lean's slack enumeration chooses the next entry $x$ no less than the previous one and discards it only if all remaining entries being at least $x$ already exceed the remaining sum. Each pair score is maximized over every admissible $m$; unused mass is carried as the remaining budget. Therefore the filters are necessary constraints and do not eliminate a possible anchored coloring state unless it is impossible under those constraints. The Cartesian degree search and integer formula give the same counts.

| $n$ | Survivors |
|---|---:|
| $24,\ldots,31$ | 0 each |
| $32$ | 1: all slacks zero, $u=12$, all six $t_{ij}=2$, score cap $0$ |
| $33$ | 8: all slacks zero with all six $t=2$ and one unused vertex; or all slacks zero with exactly one of six $t=3$ and all others $2$, no unused vertex (six choices); or slacks $(0,0,0,1)$, $u=12$, all six $t_{ij}=2$, cap $0$ |

At $n=33$ the cap is $0$ in the first and last possibilities, and $4$ for each of the six middle possibilities. These are integer relaxation survivors, not actual graphs.

## 5. A two-vertex bucket with two tight blocks

If both $s_i=s_j=0$ and $t_{ij}=2$, all four vertices on each private side have at least one bucket neighbor, since they miss at least one opposite vertex and their opposite block has zero slack. If a private vertex saw **both** bucket vertices, it would share a bucket neighbor with **every** opposite private vertex, so every one of the four cross pairs involving it would be a nonedge. This contradicts its pointwise missing bound of at most two. This applies in both orientations, so each private vertex sees exactly one bucket vertex and hence misses exactly one opposite private vertex. The missing graph is a perfect matching.

A bucket vertex meeting both private sides can therefore have only one neighbor in each (the two neighbor sets form a missing rectangle in that matching). The other bucket vertex would then have to cover the remaining three on each side, impossible in a matching rectangle. Thus there are two pure bucket vertices: one complete to $X_i$ and anticomplete to $X_j$, and one vice versa.

Fix a single proper five-coloring of $G-(M-\{m_i\})$ for each index $i$. The five members of $S_i$ have different colors. Every $y\in X_j$ gets the color of its unique matched nonneighbor in $X_i$ because it sees all other members of $S_i$, including $m_i$. Hence $X_i$ and $X_j$ both use exactly the four colors other than the color of $m_i$. Each of the two bucket vertices is adjacent to every member of one of these two private blocks, forcing it to the color of $m_i$ in **this same fixed coloring**. In particular any two such normal buckets sharing an index are mutually anticomplete, and the internal bucket edge is absent as well.

## 6. Eliminate the survivors

**Order 32, or order 33 with one unused vertex.** Six normal buckets with pairs as labels can have edges only between complementary pairs (the disjointness graph of two-subsets of a four-set is the union of three isolated edges). Thus their union is at most two-colorable. The only further possibility here is one unused high-defect vertex, making $G[U]$ at most three-colorable. This contradicts $\chi(G[U])\ge4$.

**Order 33, all tight, one exceptional pair of size three and no unused vertices.** Choose $i$ outside the exceptional pair. All three buckets incident to $i$ are normal. For every $x\in X_i$ and each $j\ne i$, there is exactly one missed vertex in $X_j$ and exactly one adjacent vertex of $U_{ij}$. So the swap equation is an equality, and replacing $m_i$ by $x$ makes another *maximizing* anchor with $|U(M')|=13$. By the order-33 inventory, that extremal anchor also has all blocks tight (the one-loose case has $|U|=12$), and thus every pair has at least two vertices.

Pick a normal pair $\{a,b\}$ not containing $i$ (at least two such pairs exist). Relative to any such swapped anchor $M'$ with the old label $i$ assigned to $x$, $U'_{ab}$ can have no inflow:
- Initially there are no old vertices missing more than two anchors.
- An old exact-pair vertex missing $i$ either becomes good or retains a missed pair involving the new index $i$.
- An old exact-pair vertex not missing $i$ keeps its old pair if adjacent to $x$, or adds $i$ and becomes a three-defect vertex. Its exact pair cannot change to a different pair.
- A newly demoted private vertex has exact pair $\{i,j\}$; all anchors and the whole $X_i$ remain good.
Thus $U'_{ab}$ consists exactly of those old $U_{ab}$ vertices adjacent to $x$. The original bucket has size two, and both must survive. Since this holds for every $x\in X_i$, either of these vertices sees all of $X_i$ and also $m_i$ (its old missed pair does not contain $i$). It survives in $G-(M-\{m_i\})$ and sees all five colors on $S_i$, impossible.

**Order 33, one loose block of size six, all $t=2$.** Every pair has upper score 0: for tight–tight this follows from (2) and the bound $C\le4$; for tight–loose, (2) gives $m\ge5$ and $C\le5$ ($d,e>0$ implies $d\le2,e\le3$ with $d$ measured on the tight side). Hence (1) forces each tight–loose pair to have $M_{ij}=5$ and $P_{ij}=10$. Each of its two bucket vertices must reach degree sum 5. It cannot have such a sum while meeting both sides, since the only allowed pair $(d,e)=(2,3)$ would give six missing edges instead of five. The tight side has only four private vertices. Therefore both bucket vertices are pure complete to the loose side and anticomplete to the tight side. The pointwise bound for each of the four tight private vertices now gives at most one missed *loose* private vertex, so $M_{ij}\le4$ instead of 5. This final contradiction proves the theorem.

## Replay and trust boundary

Run `python3 inventory.py` and `lean Inventory.lean` (Lean 4.33.1; Lean core only, no Mathlib download). Python separately derives the two finite bounds and lists every order-33 inventory. Lean checks the *arithmetic outputs*, using ordinary kernel reduction via `decide`, not `native_decide`, axioms, or `sorry`. The graph-to-inventory bridge, pure-bucket lemma, and final order-32/33 contradictions above are written mathematical proofs, not end-to-end Lean formalization. No exact official theorem has been verified or submitted. A candidate's subsequent end-to-end formalization must use the original hypotheses and label the additional order/clique assumptions clearly.
