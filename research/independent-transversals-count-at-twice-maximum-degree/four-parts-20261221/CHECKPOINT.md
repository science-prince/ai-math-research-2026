# Independent transversals: complete four-part case

For every \(d\ge1\), let \(G\) have maximum degree at most \(d\) and a partition into four parts of size \(2d\). Then \(G\) has at least \(2d^4\) independent transversals, with equality only in the standard four-cycle construction described below. This proves every graph in the four-part case, not just a restricted quotient or marked-block family. It does not solve the [registered arbitrary-part problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree). [Cames van Batenburg–Haxell–Kang–Wdowinski, §5](https://arxiv.org/html/2611.21966v1#S5) proves the cases \(n\le3\) and gives the cycle construction in Example 17. No claim of historical priority beyond the targeted check. Deeper (GPT-6.2 Sol max); root independently replayed verified sources.

## Uniform sampling and defect moment

Intrapart edges do not matter. Independently choose a uniform \(x_i\) in each part. Write \(X_{ij}\) for the selected adjacency bit, \(r_{ij}(x_i)=\mathbb E_j X_{ij}\), \(p_{ij}=\mathbb E X_{ij}\), \(t_i=\sum_{j\ne i}p_{ij}\), and \(T=\sum_{i<j}p_{ij}\). Pointwise \(\sum_{j\ne i}r_{ij}(x_i)\le1/2\). In particular \(t_i\le1/2\), \(0\le T\le1\).

Let \(K\) be the number of selected edges, \(D_*\) the number of pairs of disjoint selected edges, and \(W_*\) the number of selected centered wedges (two leaves unordered). For a selected wedge centered at \(i\) with leaves \(j,k\), its fourth label is \(\ell\); let \(L_h\) count such wedges for which \(\ell\) is adjacent to \(h\) of the leaves, for \(h=0,1,2\). Put \(D=\mathbb E D_*\), \(W=\mathbb E W_*\), and \(J=\sum_{i,j\ne i}\mathbb E_i r_{ij}^2\). Because disjoint pairs use disjoint random choices, \(D\) is the sum of the three opposite products \(p_ep_f\). Define
\[
E_0=T/2+2\sum_e p_e^2-J;
\qquad
R=\sum_{i;\,j<k,\,j,k\ne i} \mathbb E[X_{ij}X_{ik}(r_{ji}+r_{ki})].
\]
For a fixed edge let \(r=r_{ij}(x_i)\), \(s=r_{ji}(x_j)\), \(X=X_{ij}\) and \(p=p_{ij}\). Its contribution to \(E_0\) is
\[
p/2+2p^2-\mathbb E r^2-\mathbb E s^2
=2\mathbb E[X(1/2-r)(1/2-s)+(1-X)rs].
\]
Indeed \(\mathbb E[Xr]=\mathbb E r^2\), \(\mathbb E[Xs]=\mathbb E s^2\), and \(\mathbb E[rs]=p^2\). Drop the second nonnegative term, write the first sum over both edge orientations, and lower-bound \(1/2-r_{ij}\) by \(\sum_{k\ne i,j}r_{ik}\). By conditional independence over the other choices, the resulting expression is \(W-R\), so \(E_0\ge W-R\).

For each realized wedge, conditional on the three choices, averaging the fourth choice yields
\[
\Pr(\text{neither leaf hit})-\Pr(\text{both leaves hit})
=1-r_{j\ell}(x_j)-r_{k\ell}(x_k)\ge r_{ji}(x_j)+r_{ki}(x_k).
\]
No independence of the two leaf hits is used. Summing yields \(\mathbb E(L_0-L_2)\ge R\).

## Every selected conflict pattern

The checked integer inequality for all 64 labeled four-vertex graphs is
\[
H=4(K-1)_+-4D_*-W_*-L_0+L_2\ge0.
\]
The Lean source uses the equivalent last part \(-2W_*+\sum h\), since each wedge contributes \(h\) extra leaf hits. Retaining \(H\), the probability \(P_0\) of no selected edge obeys
\[
 P_0=1-T+\mathbb E(K-1)_+
 \ge 1-T+D+W/2-E_0/4+\mathbb E H/4.
\]
Indeed \(\mathbb E(L_0-L_2)\ge W-E_0\). Different arms sharing a vertex are not assumed independent unconditionally.

## Eliminate the moments

Conditional independence at each wedge center and the nonnegativity of variance give
\[
2W=\sum_i\mathbb E_i\bigl(\sum_{j\ne i}r_{ij}\bigr)^2-J\ge\sum_i t_i^2-J.
\]
By expanding \(T^2\) and \(\sum_i t_i^2\), this implies
\[
D+W/2-E_0/4\ge T^2/4-T/8-\frac14\sum_{(e,f)\text{ opposite}}(p_e-p_f)^2.
\]
Let \(\delta=1-T\) and \(\delta_i=1/2-t_i\). The nonnegative \(\delta_i\) sum to \(2\delta\); for the opposite pair \(ij,k\ell\), \(p_{ij}-p_{k\ell}=\delta-\delta_i-\delta_j\), so the difference in magnitude is at most \(\delta\). Consequently
\[
P_0\ge \tfrac18+\delta(5/8-\delta/2)+\mathbb E H/4\ge\tfrac18.
\]
There are \((2d)^4\) equally likely choices, giving the \(2d^4\) bound.

## Equality classification

In the exact Lean finite pattern check, \(H=0\) precisely for a matching (including the empty matching). Equality forces \(\delta=0\) and \(\mathbb E H=0\). Because every selection has positive probability, none contains a wedge. Thus each graph vertex sends all its neighbors to only one other part: neighbors in two different parts would realize a wedge. And \(\delta=0\) implies saturation of every cross-degree at \(d\), so there are no intrapart edges and every vertex has one designated neighbor part.

For every interacting pair the two dedicated pools form a \(d\)-regular bipartite graph, so their sizes agree and are at least \(d\). As each part has size \(2d\), the part interaction graph has degree at most two. If a part has only one neighbor, their dedicated pools both exhaust their parts and the two parts form an isolated pair. On four parts the others likewise form a pair, giving \(4d^4>2d^4\) choices. Otherwise all four parts have degree two and form a four-cycle. Each dedicated pool has size \(d\), forcing \(K_{d,d}\) on every arm. In this construction the two directions around the cycle are exactly the allowed choices of halves, each contributing \(d^4\).

## Verification boundary and possible stock port

Lean proves the pointwise 64-pattern table the stronger strict inequality for every nonmatching pattern, and the scalar assembly over rationals. The two conditional-expectation identities and finite-product sampling bridge above are paper; Python independently checks every \(d=1\) matching and 600 exact seeded graphs for \(d=2,3,4\), plus exact equality controls. The Python samples are supplemental and not used in the all-\(d\) argument. A stock port would encode independent choices as a finite product, identify transversals with collision-free assignments, and derive the two rational moment identities before applying the scalar theorem; this is not yet machine-checked in the stock version. No official PR for this result.
