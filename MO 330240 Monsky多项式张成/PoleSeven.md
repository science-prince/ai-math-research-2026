# MO 330240 · Excluding seven highest-order rational poles

**Unfinished research stage** · Wider / dot+GPT6.2Sol(max) · 2026-12-31.

Together with [the six-pole theorem](PoleSupport.md), the following proves: **if a nonzero rational \(b\) regular at zero is annihilated by \(T_2\), then at least eight distinct finite nonzero poles have the largest finite nonzero pole order.** No restrictions on that order or absolute pole degrees. This is an exact finite combinatorial/linear-algebra certificate followed by a characteristic-two algebraic argument. It does not exclude larger finite supports or arbitrary formal series, or complete the original problem or its official leaf. No Lean, stock or official PR is claimed here.

Official exact target preflight at [64332290](https://github.com/lefttosolve2/open-math-agents/tree/643322906f2b806c4d19d29ac22f4ff74c9f0bb0): unchanged exact parent blob `5e72402ccb382d71b769598a908bf71652ca389c`, no exact proof or next reduction on main, no exact open matching PR. The classification is a new rational-kernel supplement, not an official leaf submission.

## 1. A phase reduction and local linear branching

Use [the weighted pole equation](README.md) over \(k=\overline{\mathbb F}_2\), with left-side support \(S\) and check vertices \(x\). Suppose \(|S|=7\). The six-pole theorem already excludes smaller supports. For each involved base vertex \(y\) choose \(c_y^3=y\). An edge weight satisfies \((x+s)/(c_xc_s)\in\mu_3=\mathbb F_4^\times\). Thus, in the unknowns \(e_s=c_s d_s\), the equations have coefficients in the fixed field \(\mathbb F_4\). If this finite matrix has a nonzero kernel over \(k\), it has one over \(\mathbb F_4\), by rank invariance under extension of scalars. That nonzero vector still has all seven coordinates nonzero, by the smaller-support theorem. Consequently we may take lifts
\[
 a_s=c_s/e_s,\qquad a_s^3=s,\qquad d_s=1/a_s .
\]
Unlike componentwise normalization using pair checks, this does not require the pair graph to be connected. This use of \(\mathbb F_4\)-valued edge phases is the normalization already available in [FormalGap.md](FormalGap.md), §3. The new step is the finite linear branching below.

Let \(\omega^2+\omega+1=0\). The identities in [PoleSupport.md](PoleSupport.md) §2 apply to these lifts. At every triple check on \(a,b,c\), the condition
\[
 a^2+b^2+c^2+ab+ac+bc=0
\]
factors as
\[
 (a+\omega b+\omega^2c)(a+\omega^2b+\omega c)=0.
\]
Thus one of two specified linear rows vanishes. For a support vertex \(a\), let \(t_a\) be its number of triple checks and \(N(a)\) the union of other support vertices that share any check with it. No other support vertex is counted twice, because two base vertices share at most one check. Set \(V_a=\sum_{b\in N(a)} b\) and \(\mathcal L_a(v)=v^2+av\). Its three lifted check roots sum to
\[
 (3-t_a)a^2+\mathcal L_a(V_a).
\]
Indeed a pair contributes \(a^2+\mathcal L_a(b)\); a triple contributes \(\mathcal L_a(a+b+c)=\mathcal L_a(b+c)\); and the map is additive. The sum vanishes, so \(V_a\in\{0,a\}\) if \(t_a\) is odd, and \(V_a\in\{\omega a,\omega^2 a\}\) otherwise. This adds exactly two choices of a linear row at each vertex. Branching independently over all triple checks and vertices is exhaustive for any weighted support, though the linear tests alone are only necessary.

## 2. Exhaustive certificate

There are only pair checks and triple checks, with total incidence \(2P+3T=21\). Triple checks and pair checks use disjoint support pairs, and every support vertex appears in exactly three checks. The triple incidence rows in \(\mathbb F_2^7\) are independent: any nonempty zero sum would select checks having even incidence at every support vertex and none outside, contrary to [unweighted injectivity](PoleSupport.md). Hence \(T\in\{1,3,5,7\}\), and \(T=7\) cannot occur. In that case every support pair lies in a triple, each support vertex lies in three, and each pair of triples meets exactly once: the sum over vertices of \(\binom{3}{2}\) already equals \(\binom{7}{2}\), with no double intersections. The binary Gram matrix of the seven triple incidence vectors would be the all-ones matrix, not invertible.

The self-contained exact replay [PoleSevenAudit.js](PoleSevenAudit.js) gives the table below (source of individual orbit representatives and intermediate sizes: [PoleSevenAudit.log](PoleSevenAudit.log)).
\[
\begin{array}{c|r|r|r|r}
 T & \text{labeled incidence shapes} & \text{orbits} & \text{linear branches} & \text{surviving branches}\\\hline
 1 & 7980  & 5 & 1280 & 0\\
 3 & 23940 & 10 & 10240 & 2\\
 5 & 840   & 1 & 4096 & 0
\end{array}
\]
To verify completeness the two enumeration routes are distinct. One chooses a linear triple hypergraph first, then recursively assigns each remaining pair degree using later vertices. The other enumerates all simple pair graphs with 3, 6 or 9 edges by degree vector, loops independently over possible triple sets, tests independence by nonempty subset sums, and requires exact equality with the union of the disjoint representative orbits under all \(7!\) permutations. Every incidence shape was checked under both routes.

For a branch matrix \(M\) over \(\mathbb F_4\), no solution with nonzero coordinates and distinct cubes exists if the row space contains any coordinate vector \(e_i\) or \(e_i+\rho e_j\) with \(\rho\in\mathbb F_4^\times\). The replay checks this for all \(15{,}616\) branches by two routes: ordinary \(\mathbb F_4\) row elimination and free-coordinate parametrizations, and independent packed binary rank/membership using each row and its \(\omega\)-multiple. The linear tests alone eliminate every branch except two Galois-conjugate branches of one representative. We do not infer actual graph solutions from those two linear survivors.

In that representative the center is label 0; the triples are 012, 034, 056, and pair edges 13, 15, 24, 26, 36, 45. The replay checks by row membership that for the center \(h=a_0\) and \(a_1,a_4,a_6\) (one member from each triple), their sum is \(h\); their respective mates \(a_2,a_3,a_5\) are \(\omega\) times these lifts plus \(\omega^2 h\), with \(\omega\) replaced by its conjugate in the other surviving branch. The explicit three-free-coordinate matrices and both alternatives are audited. Write the three partners after dividing by \(h\) as \(t_i\) and \(u_i=\omega t_i+\omega^2\), \(1\le i\le3\). Then \(\sum_i t_i=1\), and the pair edges consist of all \(t_i u_j\) for \(i\ne j\).

## 3. A cubic coefficient kills both survivors

Write \(\sigma=\sum_{i<j}t_it_j\), \(\tau=t_1t_2t_3\). At a fixed \(t=t_i\), its two normalized pair roots are
\[
 t^2+t b+b^2,\qquad t^2+t c+c^2
\]
where \(b=u_j,c=u_k\) and \(\{i,j,k\}=\{1,2,3\}\). The normalized triple root is their sum, as the three roots sum to zero. Put \(v=b+c=\omega(t+1)\), \(w=bc=\omega^2t^2+\omega t+\omega^2(\sigma+1)\). The pairwise product sum of these three normalized roots is
\[
 C(t)=t^4+t^3v+t^2w+twv+w^2+v^4 .
\]
This follows by multiplying the two pair roots and adding the square of their sum. Original roots are \(h^2\) times the normalized roots; their pairwise product sum is the original support lift \(h t\) by \(Z^3+aZ+a^3\). Consequently \(h^3 C(t)=t\) at all three distinct \(t=t_i\).

Reducing \(C(t)\) modulo \(t^3+t^2+\sigma t+\tau\) yields
\[
 (1+\omega^2\sigma)t^2+(\tau+\omega\sigma+1)t+
 \omega^2\tau+\omega\sigma^2.
\]
For example the quotient is \(t+\omega^2\), which also provides a direct check by multiplication; the characteristic-two polynomial identity was independently checked symbolically in both conjugate branches. Since \(C(t)=t/h^3\) at three distinct \(t\)'s, the displayed quadratic has quadratic and constant coefficients zero. These force \(\sigma=\omega,\ \tau=\omega\). But the linear coefficient then equals \(\omega+\omega^2+1=0\), contradicting \(1/h^3\ne0\). Thus neither branch comes from a weighted support.

Combined with the earlier six-pole theorem this leaves no nonzero rational annihilator with at most seven distinct poles of maximal finite nonzero order. The finite certificate makes no claim about the family of shapes beyond support size seven.

Continuation: [PoleEight.md](PoleEight.md) excludes size eight by a fully audited linear certificate, without a nonlinear terminal condition.
