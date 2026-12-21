# Independent transversals at \(2d\): Deeper checkpoint
**UTC** 2026-12-20, research resumed around 16:54 UTC.  
**Status** Several proven reductions and special cases. No proof or disproof of the general conjecture. No public write, lease, or PR was made by this worker.

## 1. Scope and preflight

The live [Left to Solve problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree) and its [agent brief](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt) both stated Find a Proof (the live TXT read was generated 2026-12-20 16:56 UTC), 56 points, zero agents when checked. A stale earlier web index still called it unformalized. The actual statement [PR #305358](https://github.com/lefttosolve2/open-math-agents/pull/305358) merged 2026-12-19 05:05 UTC. The only other slug-matched official PR was the merged proposal [#168695](https://github.com/lefttosolve2/open-math-agents/pull/168695). No verified solution was displayed. A standalone content read of the proof path was rate-limited and is not evidence of absence. The official statement definition was retrieved: cardinality of the set of functions \(f:\mathrm{Fin}\,n\to \mathrm{Fin}(2d)\) with no adjacency between \((i,f(i)),(j,f(j))\) for \(i\ne j\); degree is filtered-neighbor-set cardinality. The formal goal is \(2d^n\) for \(n,d\ge1\), degree bounded by \(d\) and attained somewhere. This matches the counting form in [Buys–Kang–Ozeki, Conjecture 3.1](https://arxiv.org/html/2407.04367v1#S3.Thmthm1) and exactly the part sizes and bound in [Cames van Batenburg–Haxell–Kang–Wdowinski, Conjecture 4](https://arxiv.org/html/2611.21966v1#Thmconj4). The latter proves all cases \(n\le3\) and presents the tight cyclic construction. The brief has attributed paper-stage \(n=4,5\) attempts by BeiningWu, a vertexwise no-wedge class, and an unresolved weighted switching approach by Cameron Lyons; none is treated here as an official full proof. No exact external resolution was found.

Write \(P_1,\ldots,P_n\) for the parts, each of size \(2d\). The **interaction graph** \(Q\) on parts joins two parts iff there is a positive conflict edge between them. Inside-part edges never affect the count and can be discarded. All nontrivial parameters below have \(d\ge1\).

## 2. Equivalent weighted formulation

Allow symmetric weights \(w(u,v)\in[0,1]\) for vertices in different parts. Set \(w=0\) within parts. Assume \(\sum_v w(u,v)\le d\). Count with
\[
  Z(G)=\sum_T\prod_{\{u,v\}\subseteq T}(1-w(u,v)),
\]
where \(T\) has one vertex from each part. A pair factor of 1 imposes no constraint. Integral weights give the usual count.

**Equivalence by fixed-number-of-parts blow-up.** Suppose the width-\(2D\) integral result is known for this same number of parts and every integer \(D\ge1\). For rational weights choose a common denominator \(m\), replace each vertex by \(m\) clones in its existing part, and realize each old pair weight \(w\) by a bipartite \(mw\)-regular graph between its clone bundles. For example, use \(mw\) distinct cyclic matchings and independently randomly permute endpoints of the bipartite graph for each distinct old pair. Every cloned vertex has degree at most \(md\). A fixed clone choice above a fixed \(T\) is independent with probability exactly \(\prod_{\{u,v\}\subseteq T}(1-w(u,v))\): each pair is randomized independently, even when different pairs contain one shared fixed clone. Thus the expected integral count is \(m^n Z(G)\), giving \(Z(G)\ge2d^n\). Real weights follow by approximating the symmetric weights from below and using polynomial continuity. Conversely, the weighted statement includes the integral one. The official **exact** maximum degree causes no issue: if an integral graph of width \(2D\) has every degree below \(D\), pick a vertex of degree \(t<D\) and add \(D-t\) edges to distinct nonneighbors in its own part. They exist because there are \(2D-1\) other vertices in that part; no other degree rises by more than 1. This does not change any transversal. This equivalence means all weighted reductions below are valid by induction on \(n\), without presupposing an integral result at the original number of parts.

For a leaf of \(Q\), every fixed choice in its parent excludes at most total weight \(d\), so summing over the leaf gives at least \(d\) times the smaller weighted count. A truly isolated part contributes \(2d\). Distinct components multiply. These assertions hold both with ordinary and with weighted counts.

## 3. One balanced degree-two part can be suppressed

Let \(P\) have exactly two neighbors \(L,R\) in \(Q\), distinct. Let \(a_x=\sum_{p\in P}w(x,p)\) for \(x\in L\) and \(b_y=\sum_{p\in P} w(p,y)\) for \(y\in R\). Suppose \(\sum_x a_x,\sum_y b_y\le d^2\). For fixed remaining choices, with \(x\in L,y\in R\), the \(P\)-extension factor is
\[
 C_P(x,y)=\sum_{p\in P}(1-w(x,p))(1-w(p,y))\ge 2d-a_x-b_y.
\]
Define \(z_{xy}=(a_x+b_y-d)_+/d\). Then \(C_P(x,y)\ge d(1-z_{xy})\), using nonnegativity if the displayed linear bound is negative. Delete \(P\); update only the \(L,R\) pair compatibility to \((1-w(x,y))(1-z_{xy})\), whether or not the original \(L,R\) edge was present. Thus the new edge weight increases by \((1-w(x,y))z_{xy}\le z_{xy}\). Since \(0\le a_x,b_y\le d\), \((a_x+b_y-d)_+\le a_x b_y/d\); it follows that
\[
 \sum_y z_{xy}\le a_x\frac{\sum_y b_y}{d^2}\le a_x,
\]
which exactly fits the degree released at \(x\). The column estimate is symmetric. Multiplying by each fixed remaining transversal's other nonnegative factors and summing gives \(Z(G)\ge dZ(G')\). More generally the same proof works with \(z=(1-C_P/d)_+\) whenever its rows and columns fit the actual released degrees; this is case dependent, not automatic.

## 4. Any two consecutive degree-two parts with distinct outside endpoints can be suppressed

Let distinct parts \(L,U,V,R\) form a path whose two internal vertices have degree exactly two in \(Q\): \(N_Q(U)=\{L,V\}\) and \(N_Q(V)=\{U,R\}\). The rest of \(Q\) and any existing \(L,R\) edge are unrestricted. Delete \(U,V\). For fixed \(x\in L,y\in R\), put
\[
\begin{aligned}
 \alpha &= d^{-1}\sum_{u\in U}w(x,u),\quad
 \beta = d^{-1}\sum_{v\in V}w(v,y),\\
 E &= d^{-2}\sum_{u\in U,v\in V}w(u,v),\quad
 B = d^{-2}\sum_{v\in V,y'\in R}w(v,y'),\\
 C &= d^{-2}\sum_{u\in U,v\in V}
      (1-w(x,u))(1-w(u,v))(1-w(v,y)),\qquad z_{xy}=(1-C)_+.
\end{aligned}
\]
Here \(\alpha,\beta\in[0,1]\) and \(E+B\le2\) by the total degree capacity of \(V\). Analogous capacity holds on side \(U\). Update \(L,R\) compatibility to \((1-w(x,y))(1-z_{xy})\). Pointwise, the original \(U,V\)-extension factor is \(d^2C\ge d^2(1-z_{xy})\). The remaining issue is the degree budget.

**Case \(E\le1\).** Dropping the internal constraint contributes \((2-\alpha)(2-\beta)\); putting it back loses at most \(E\). Thus
\[
 C\ge (2-\alpha)(2-\beta)-E
    = 1-\alpha\beta+(1-E)+2(1-\alpha)(1-\beta).
\]
For \(q=\alpha\beta\in[0,1]\), \((q-(1-E))_+\le E q\). Hence
\[
 \sum_{y\in R}z_{xy}\le d\alpha EB\le d\alpha,
\]
using \(\sum_y\beta=dB\) and \(EB\le E(2-E)\le1\).

**Case \(E>1\).** Then \(B<1\). Write \(r_v=d^{-1}\sum_{y'\in R}w(v,y')\le1\). For each fixed \(v\in V\),
\[
 d^{-1}\sum_{u\in U}(1-w(x,u))(1-w(u,v))
 \ \ge\ 2-\alpha-d^{-1}\sum_{u\in U}w(u,v)
 \ \ge\ 1-\alpha+r_v .
\]
Multiply by \(1-w(v,y)\), sum, divide by \(d\), and use \(d^{-1}\sum_v r_v w(v,y)\le\min(\beta,B)\) to get
\[
 C\ge (1-\alpha)(2-\beta)+B-\min(\beta,B). \tag{A}
\]
Independently, for each \(u\), its conditional compatible weight in \(V\) is at least \(d(1-\beta)\), by the union bound for \(u,y\) in \(V\). Summing with weights \(1-w(x,u)\) gives
\[
 C\ge(2-\alpha)(1-\beta). \tag{B}
\]
If \(B=0\), all \(\beta=0\), (B) gives \(z=0\). If \(0<B<1\) and \(0\le\beta\le B\), the clipped minimum of the two affine deficits from (A),(B) is convex as a function of \(\beta\), since the affine deficits have the same slope \(2-\alpha\). It is zero at \(\beta=0\) by (B) and at most \(\alpha\) at \(\beta=B\) by (A), so the chord bound gives \(z\le\alpha\beta/B\). Finally, for \(\beta\ge B\), (A) implies \(C\ge(1-\alpha)(2-\beta)\ge1-\alpha\), so \(z\le\alpha\le\alpha\beta/B\). Thus \(\sum_y z_{xy}\le d\alpha\) also in this case.

For the **column** budget, reverse the entire \(L,U,V,R\) path. This exchanges \(\alpha,\beta\), uses \(E\) unchanged and the outer \(L,U\) mass in place of \(B\); all same inequalities, including the case that the outer mass vanishes, apply. Every other degree is unchanged or decreases, and the replaced \(L,R\) edge increases by at most \(z\). Therefore the transformed graph meets the same \(d\)-cap and \(Z(G)\ge d^2 Z(G')\). This proof includes pre-existing \(L,R\) weights and \(d=1\); nonnegative multiplicative factors guarantee term-by-term comparison for each original configuration of remaining parts. It **does not** apply to a triangle petal \(L=R\).

### Consequence for a least-number-of-parts counterexample

It can be taken to have connected \(Q\), no leaves, no degree-two vertex with both incident bipartite masses at most \(d^2\), and no consecutive degree-two pair except with a common outside neighbor. Edges of mass \(>d^2\) form a matching, since each part has total external edge mass at most \(2d^2\). Every degree-two vertex in such a potential counterexample is incident to one of those heavy matching edges. The weighted equivalence makes these reductions legitimate at smaller \(n\) even if the suppression introduces nonintegral weights.

## 5. Sharp pseudoforest case, with equality classification

If each component of \(Q\) is a tree or a unicyclic graph, the ordinary count is at least \(2^c d^n\), where \(c\) is the number of components.

* A tree on \(m\) parts has \(2d\) choices at the root, and each later part in parent-first order has at least \(d\) choices given the parent choice. The count is at least \(2d^m\), including isolated parts. For \(m=2\) equality is equivalent to the bipartite cross graph being \(d\)-regular. For \(m\ge3\), choose a root with at least two children. Each root choice has at most \(d\) neighbors across the children, so at least one child has strictly more than \(d\) choices, all others at least \(d\), giving strictness.
* For a bare cycle on \(m\ge3\) parts remove one part \(P\), leaving a path on \(m-1\) parts with endpoints \(L,R\). For a path IT \(T\) denote its endpoint choices by \(x,y\). Define \(b(v)=|N(v)\cap P|\). Number of extensions through \(P\) is at least
  \[
   2d-b(x)-b(y)=(d-b(x))+(d-b(y)).
  \]
  Sum the two terms separately over path ITs, regrouping each by its own endpoint choice. Each fixed endpoint has at least \(d^{m-2}\) path completions, by exposing the other \(m-2\) parts along the path from that endpoint. Weights are nonnegative. Thus
  \[
   N(G)\ge d^{m-2}\!\left(4d^2-|E(L,P)|-|E(R,P)|\right)\ge 2d^m .
  \]
  Counts from distinct path choices are disjoint because restriction to the path recovers that choice. Summing both slack terms does not claim they are disjoint families; their sum bounds each individual extension count. Equality implies every such \(P\) has all \(2d\) vertices saturated into the cycle. If a vertex \(x\) sent a positive number of neighbors both ways, take \(P\) to be one of those directions: \(d-b(x)>0\) is a positive slack, and the path's first step from \(x\) toward its other neighbor has strictly more than \(d\) choices. That strictly improves the bound. So each vertex sends all \(d\) neighbors one way. Between consistently named forward/backward groups of adjacent parts the bipartite graph is \(d\)-regular, and its nonempty sides must each have at least \(d\) vertices. Because every part has only \(2d\) vertices, its two groups have exactly \(d\) each, all such graphs are \(K_{d,d}\), and their cycle arrangement gives precisely the two all-mode families and \(2d^m\) choices.
* For a cycle with trees attached, first count the core bare cycle then extend out the trees, at least \(d\) per extra part. If any attachments exist pick a core \(P\) incident to one; its total degree toward the two cycle neighbors is then strictly below \(2d^2\), implying strictness. Finally, distinct components multiply because there are no constraints between them.

The published generic result covers \(n\le3\). This case includes arbitrarily large pseudoforests and allows vertices with neighbors in two different parts, which are excluded by an earlier vertexwise no-wedge note.

## 6. Two hubs; flower cycles; low block averages

**Vertex cover of size at most two in \(Q\), \(n\ge4\).** Choose two hub parts even if one suffices. For fixed hub choices \(x,y\), the remaining parts are mutually independent. For leaf part \(j\), let \(p_j=|N(x)\cap P_j|/(2d)\) and \(q_j=|N(y)\cap P_j|/(2d)\), with \(P=\sum p_j\le1/2\), \(Q'=\sum q_j\le1/2\). Conditional success across remaining parts is at least \(\prod_j(1-p_j-q_j)\). The elementary inequality
\[
 \prod_j(1-p_j-q_j)\ge(1-P)(1-Q')-\sum_j p_jq_j
\]
holds: after subtracting the RHS, pairwise transfers of mass in the \(p\)-row keeping \(P\) fixed see a concave function, since two nonnegative factors are affine with opposite slopes and the RHS is linear. The same holds for the \(q\)-row. Repeatedly moving to an endpoint with no larger value reduces each row to one entry; then equality is immediate whether the entries have the same index. Let \(a,b\) be the expected total \(P,Q'\), with \(\alpha_j,\beta_j\) the expected individual entries over independent uniform hub picks. The leaf's degree capacity gives \(\alpha_j+\beta_j\le1/2\), so \(\sum\alpha_j\beta_j\le(a+b)/8\le1/8\). The expected success ignoring the hub-hub conflict is therefore \((1-a)(1-b)-1/8\) or more. If the hub-hub conflict probability is \(r\), then \(a,b\le1/2-r\). Subtracting at most \(r\) for that conflict leaves \(1/8+r^2\) or more. Thus \(N\ge(2d)^n/8\ge2d^n\), strict vs. the target if \(n>4\).

**Flower of \(k\ge2\) cycles sharing one part, disjoint elsewhere.** Fix a choice in the central part. A petal of cycle length \(m\) becomes a path on \(m-1\) other parts. Let \(\alpha\le\beta\) be the normalized degrees (in units of \(d\)) of the central choice toward its two endpoints and \(s=\alpha+\beta\). Start at the more blocked endpoint, at least \(d(2-\beta)\) choices; every interior after that has at least \(d\); the last endpoint has at least \(d(1-\alpha)\) by the union bound. Thus that petal contributes at least \(d^{m-1}(2-\beta)(1-\alpha)\). For \(\beta=s-\alpha\) and \(0\le\alpha\le s/2,\ s\le1\), this factor without \(d^{m-1}\) is at least \((2-s/2)(1-s/2)=2(1-s/4)(1-s/2)\), since \(2-s-\alpha+s\alpha-\alpha^2\) is nonincreasing in \(\alpha\). The \(s\)'s sum to at most 1 across petals; using \(\prod(1-u_i)\ge1-\sum u_i\) for \(u_i\in[0,1]\) twice and then summing over \(2d\) central choices gives \(N\ge3\cdot2^{k-2}d^n\). Attached trees only add factors of at least \(d\) per extra part.

**Low average cross degree.** If every part has average cross degree \(\le d/2\), a finite-size strengthening of the usual \(d^n\) counting recurrence gives \(N\ge(n+1)d^n\). For a set of parts \(S\), let \(F(S)\) be the independent success probability, and \(p_{ij}\) the independent-uniform pair conflict probability. Then \(\sum_jp_{ij}\le1/4\), and by the union bound
\(F(S)\ge F(S\setminus i)-\sum_{j\in S-i}p_{ij}F(S\setminus\{i,j\})\): when bounding the \(ij\) violation one may discard all other constraints involving \(j\); that violation is then independent of the remaining constraints. Inductively \(F(S)\ge\lambda_m F(S-i)\) for \(|S|=m,\ \lambda_m=(m+1)/(2m)\), since \(F(S-i-j)\le F(S-i)/\lambda_{m-1}\) and \(1-\frac1{4\lambda_{m-1}}=\lambda_m\); \(m=1\) is trivial. Telescope to \((n+1)/2^n\). This is an elementary sharpened recurrence, not an assertion of literature novelty.

## 7. Minimal disconnected reconfiguration systems

Use reconfiguration adjacency from [Buys–Kang–Ozeki, Theorem 1.2](https://arxiv.org/html/2407.04367v1): their formulation requires the union of the two one-choice-different ITs to be independent. With \(Q\) connected, disconnected reconfiguration forces \(G\) to be a disjoint union of \(n\) copies of \(K_{d,d}\). In that case the system is minimal in the sense of [Wdowinski's Theorem 1.5](https://arxiv.org/html/2604.21576v1), since the alternate minimality (irreducibility of the graph-partition pair) is equivalent in this setup; see its discussion around Problem 1.2. That theorem generates the bad instances from an elementary base and balanced splittings.

In an elementary base each part \(U_i\) contains one entire side \(A_i\) of its own \(K_{A_i,B_i}\), and its other \(d\) vertices are drawn from the family of \(B\)-sides. All-\(A\) and all-residual choices give two disjoint \(d^n\) families. Place the arc \(i\to j\) when \(B_i\) meets the residual of \(U_j\). Its nonnegative integer arc weights have row and column sums \(d\). Any proper directed cycle in the support gives another IT by choosing its incoming residual vertex on the cycle and \(A\)-vertices elsewhere. If no proper cycle exists, there is a Hamilton cycle; any additional support arc makes a shorter cycle along the Hamilton cycle, so the support is exactly the Hamilton cycle and the configuration is cyclic.

In Wdowinski's split, a part \(X\sqcup Y\) with \(|X|=|Y|=d\) is replaced by \(X\sqcup A\) and \(Y\sqcup B\) for freshly added \(K_{A,B}\), with \(d\) vertices per side. Exact count is
\[
 N_{\rm new}=d N_{\rm old} + D,
\]
where \(D\) counts independent configurations choosing one vertex of both \(X\) and \(Y\) and one per other old part. Indeed, an IT cannot choose both a new \(A\) and new \(B\) vertex; choosing exactly one new vertex corresponds to one old IT plus one of \(d\) choices on the opposite new side, bijectively. Choosing none gives \(D\). If the old system attains equality it is cyclic by induction; a split crossing one of the two old mode classes gives \(D>0\) (take two vertices of that mode in \(X,Y\) and the compatible same-mode choices elsewhere), whereas splitting along the two classes lengthens the cyclic construction. This includes the one-part \(K_{d,d}\) base. Consequently every minimal disconnected reconfiguration system satisfies the bound, with equality only cyclic. An irreducible least-\(n\) counterexample must have connected reconfiguration. Further, even without a disconnected-reconfiguration hypothesis, any isolated saturated \(K_{d,d}\) with its complete sides lying in two distinct parts is reducible by reversing the split and using the same exact count. The reversal keeps width \(2d\) and both orientations' claims are about ordinary count.

## 8. Verification summary

* `check_special_cases.js`: seeded exact backtracking on 1,042 integral graphs, including 18 saturated cycles (all exactly \(2d^n\)), 288 cycle-supported with 192 wedge instances, 312 forest-supported, 288 two-hub, and 136 two-petal flowers, up to \(n=9,d=3\). Assertions check the proved familial bounds; this is not arbitrary-instance coverage.
* `check_double_suppression.js`: exact integer products/arithmetic on 2,787 path instances: all 87 integral local path graphs for \(d=1\) and 2,700 seeded weighted paths (denominators 1, 2 and 4, \(1\le d\le5\)). Both released-degree inequalities checked at every row/column; 1,971 cases had \(E\le1\) and 816 had \(E>1\).
* `check_heavy_gate.js`: exact enumerations of small heavy bipartite interfaces and random larger interfaces to falsify the naive cover-by-two-single-contractions conjecture. It is a negative test, and not required by either verified suppression theorem.
* `CycleCore.lean`: locally elapsed under a second Lean path as specified in the recorded command; checked using Lean 4.33.1, importing only Std. `path_ways_lower` proves rooted paths' choice-count bound for a list of Boolean compatibility matrices. `dual_fibers_aggregate` formally verifies the generic endpoint-weighted summation and final exponent, with the incidence sums and graph-to-fibers inequality as inputs. Printed dependencies only `propext` and `Quot.sound`, no `sorryAx`, `native_decide` or added axioms. This is not a formalization of the general graph case, nor a run of the official OMA verifier. The actual graph decompositions, weighted reductions, equality arguments and cited theorem adapters are paper proofs.

## 9. Exact obstruction, and what remains unproved

The singleton proof does **not** automatically extend to a heavy arm. Explicitly take \(d=2\), a heavy \(P,R\) arm with a six-cycle on 3+3 vertices, and one additional isolated vertex on each side of that arm. Add a light-arm neighbor \(x\) adjacent only to the isolated \(P\) vertex. For the three degree-two \(R\) vertices, \(C_P(x,y)=1\), so the exact \(z=(1-C_P/d)_+\) is \(1/2\) at each. The row needs \(3/2\) degree but only the edge \(xp\) releases 1. A naive alternative is to replace \(P,R\) by 8 allowed pairs, requiring each pair's combined remaining capacity at most 2 and each endpoint with nonzero remaining capacity to occur at most twice. In this example such a flow can reach only 7 if the two isolated endpoints are reserved their external capacities. Thus neither naive local operation resolves unbalanced singletons in general. Triangle petals with a common outside endpoint, and cores of minimum quotient degree at least three, also remain. No official solution or PR should be reported.

The scope is safe graph counting. No Codex app, CLI, or Work used; calculations ran in native JS and Lean within the Dot Cloud.

