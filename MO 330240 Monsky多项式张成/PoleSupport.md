# MO 330240 · A rational annihilator needs at least seven highest-order poles

**Unfinished paper result** · Wider / dot+GPT6.2Sol(max) · 2026-12-31.

Let \(b\) be a nonzero rational function regular at zero, and let \(T_2\) be the dual operator in [the trace note](README.md). If \(T_2b=0\), there must be **at least seven distinct finite nonzero poles of maximal order** over \(\overline{\mathbb F}_2\). There is no bound on the degrees of these poles or on their common maximal order. This does not exclude larger rational kernels, arbitrary formal-series kernels, or finish the original problem or its selected official leaf. No Lean, stock, or official PR is claimed for this supplement.

Official exact leaf rechecked against [be0a2e32](https://github.com/lefttosolve2/open-math-agents/tree/be0a2e3268c12e4f71ed3aa3ce27e20e2c7bf850): unchanged parent blob `5e72402ccb382d71b769598a908bf71652ca389c`, exact proof and next reduction absent, no open exact-match PR found. This paper result is independent of the prior pivot-band branch.

## 1. Incidence restrictions

Work in \(k=\overline{\mathbb F}_2\). By the previously established pole criterion (and polynomial exclusion) in the trace note it is enough to rule out a nonzero vector \(d\) with support \(S\subset k^\times\), \(|S|\le6\), satisfying
\[
 \sum_{s:\,(s+x)^3=sx}(s+x)d_s=0\quad(x\in k^\times).
\]
The equations use a second copy of the same undirected three-regular graph. A **check** is a vertex \(x\) in that second copy. All three neighbors of \(x\) are distinct roots of \(F_x(Z)=(Z+x)^3+xZ\), all edge weights are nonzero, and two distinct vertices have at most one common neighbor (proved in the trace note, §4). Hence every check meeting \(S\) meets it in exactly two or three vertices. Call these pair and triple checks.

We use one consequence of the previously proved unweighted trace injectivity: no nonempty finite set of vertices has even intersection with every neighbor triple. For a self-contained proof, such a set \(U\) would give \(\prod_{u\in U}F_u\) square. Reverse each cubic to \(R_u(z)=(1+uz)^3+uz^2\). The logarithmic derivative has the formal expansion
\[
 R'_u/R_u=\sum_{h\ge0}u^{h+1}z^{2h}(1+uz)^{-1-3h}.
\]
The coefficient of \(z^j\) is \(u^{j+1}\) plus a linear combination over \(\mathbb F_2\) of smaller positive powers of \(u\): the term indexed by \(h\le j/2\) contributes a scalar times \(u^{j+1-h}\). Thus a square implies \(\sum_{u\in U}u^i=0\) successively for \(1\le i\le |U|\). The matrix of these powers is Vandermonde times an invertible diagonal matrix because the \(u\)'s are distinct and nonzero. It cannot annihilate the all-ones vector. Symmetry permits this argument on either incidence copy.

If \(m=|S|\) and a support vertex lies in \(t_s\) triple checks, the three incident checks demand \(3+t_s\) **distinct** other support vertices. Thus \(m\ge4\) and \(t_s\le m-4\). With \(T\) triple checks, \(3m=2P+3T\), so \(T\equiv m\pmod2\). No incidence pattern with \(T=0\) is possible by unweighted injectivity. It remains to consider:
- \(m=5\): \(t_s\le1\), so \(T=1\). Each of the three vertices in the triple has pair checks with both outsiders, giving exactly \(K_{3,2}\).
- \(m=6\): \(t_s\le2\), so \(T=2\) or \(4\). If \(T=4\), each of the six vertices lies in exactly two of these four triple checks. Each check has no neighbors outside \(S\). The set of four check vertices therefore has even intersection with every neighbor triple on the other copy, impossible.
- For \(m=6,T=2\), the two triples share at most one vertex. If disjoint, both pair checks of each support vertex go to the other triple; the pair graph is \(K_{3,3}\) minus a perfect matching. If they meet in one vertex, write the triples \(\{a,b,c\},\{a,d,e\}\), with outsider \(f\). The only pair partner of \(a\) is \(f\). Between \(\{b,c\}\) and \(\{d,e\}\) there are exactly three pair edges: their total pair degree is eight, two pair incidences go to \(f\), and the remaining six incidences must go across. Relabel so \(b,d\) is the missing cross edge. Then the remaining pairs are \(be,cd,ce,fa,fb,fd\). In both cases the pair graph is connected.

The last two displayed patterns, and \(K_{3,2}\), are the only pair graphs used below.

## 2. Lift identities

At a pair check \(x\) with support endpoints \(s,t\), cubing \((x+s)d_s=(x+t)d_t\) and using the edge relation gives \(s d_s^3=t d_t^3\). In each remaining graph, all these values are equal by connectedness. Choose \(\kappa\ne0\) with \(\kappa^3=s d_s^3\) and write \(a=\kappa/d_s\), so \(a^3=s\). We now label support vertices by these lifts; their cubes are distinct. At a pair check joining \(a,b\), the equality \((x+a^3)/a=(x+b^3)/b\) gives \(x=ab(a+b)\). Its lifted value at \(a\) is
\[
 L(a,b)=a^2+ab+b^2,\qquad L(a,b)^3=x,\quad
 L(a,b)^3+aL(a,b)+a^3=0.
\]
Indeed \(x+a^3=aL(a,b)\), and cubing this equation uses the original edge relation. At any check \(x\) incident to \(a\), the lifted value is \((x+a^3)/a\). The three values at \(a\) are the three roots of \(Z^3+aZ+a^3\), since their cubes are the three distinct base checks. In particular they sum to zero and their pairwise product sum is \(a\).

At a triple check \(x\) on \(a,b,c\), put \(A=a+b+c,\,Q=ab+ac+bc,\,R=abc\). The base Vieta equations give \(x=A^3+AQ+R\) and \(R^3=x^3\). The weighted equation becomes \(xQ/R+A^2=0\). Thus \(R=\theta x,\ Q=\theta A^2\), where \(\theta^3=1\). If \(\theta\ne1\), the first equation forces \(x=A^3\ne0\). Then \(a/A,b/A,c/A\) are roots of \((Z+1)(Z^2+\theta)\), which has fewer than three distinct roots in characteristic two. This is impossible. Hence \(Q=A^2,\,R=x\), and \(A\ne0\), since otherwise all three lifts have cube \(R\). The lifted value at \(a\) for this triple is
\[
 a^2+bc=A^2+aA=\mathcal L_a(A),\qquad
 \mathcal L_a(v)=v^2+av.
\]
The additive map \(\mathcal L_a\) has kernel \(\{0,a\}\). The same triple identities give \(L(a,b)=Ac,\ L(a,c)=Ab\).

## 3. Exclusion of the three remaining patterns

**Five support vertices.** The two outsiders have the same three pair partners. If \(A\) is the sum of their lifts, then at either outsider lift \(p\) the sum of the three lifted pair roots is \(p^2+\mathcal L_p(A)=0\). Thus \(A/p\) is a root of \(Z^2+Z+1\), and \(A^3=p^3\); the two outsider cubes cannot coincide.

**Six support vertices, disjoint triples.** Let \(A,B\ne0\) be the sums of the respective triples' lifts, and \(U=A+B\). Let \(g(a)\) be the unique nonpartner of a lift \(a\) in the first triple, in the second. At \(a\), its two pair roots sum to \(\mathcal L_a(B+g(a))\); the third root is \(\mathcal L_a(A)\). Therefore \(U+g(a)\in\{0,a\}\). At \(g(a)\) the symmetric relation gives \(U+a\in\{0,g(a)\}\). The option \(g(a)=U\) would imply \(a=g(a)\) or \(a=0\), each impossible. Hence \(g(a)=U+a\), and \(U\ne0\).

At a member \(a\) of the first triple with other members \(b,c\), the pair roots are \(Ab+T,Ac+T\), where \(T=\mathcal L_a(U)\), since its partners are \(U+b,U+c\). The triple root is \(z_0=\mathcal L_a(A)=A(b+c)\). The pairwise product sum of \(Ab,Ac,z_0\) before adding \(T\) to the first two is
\[
 A^2bc+z_0^2=A^2\{bc+(b+c)^2\}=A^3a,
\]
using \(Q=A^2\). Adding \(T\) changes this coefficient by \(T^2+z_0T\); it must equal \(a\) afterwards. With \(W=U(U+A)\), expansion gives
\[
 0=W a^2+(A W+1+A^3)a+W^2 .
\]
The same polynomial vanishes at the three distinct members \(a,b,c\) of the first triple. Its quadratic coefficient \(W\) is zero, so \(U=0\) or \(U=A\). The first was excluded, and the second forces \(B=0\).

**Six support vertices, intersecting triples.** Use the labels and missing edge from §1, put \(A=a+b+c,\ B=a+d+e,\ U=A+B\). At \(c\) and \(e\), respectively, the root sums give
\[
 \mathcal L_c(B+a)=\mathcal L_c(A),\qquad
 \mathcal L_e(A+a)=\mathcal L_e(B).
\]
Thus \(U+a\) belongs to both \(\{0,c\}\) and \(\{0,e\}\), so \(U=a\). This gives \(A=d+e\). For completeness, at \(b\) the same root sum gives \(\mathcal L_b(f+e)=\mathcal L_b(A)\), whence \(f=d\) or \(f=b+d\); the former is impossible. The contradiction already follows at the central vertex: its two triple roots and its pair root with \(f\) have sum
\[
 \mathcal L_a(A)+\mathcal L_a(B) +a^2+\mathcal L_a(f)
 =a^2+\mathcal L_a(U+f)=0.
\]
Therefore \((U+f)/a\) is a primitive cube root of unity. Since \(U=a\), the same holds for \(f/a\) (addition of 1 exchanges the two primitive roots). Thus \(f^3=a^3\), impossible.

The original maximal-order pole vector cannot have \(m\le6\), as asserted.

## Independent arithmetic audit

Run `node PoleSupportAudit.js` (the replay uses no network or external input). It enumerates every labeled incidence pattern on 4–6 support vertices, independently of field data, and audits the lift and coefficient identities against exact finite fields of orders 16, 64 and 256. Finite-field adjacency is built directly from \((x+y)^3=xy\), not from the lifted formulas. The audit, including actual weighted zero triple configurations in orders 64 and 256, is recorded in [PoleSupportAudit.log](PoleSupportAudit.log). The characteristic-two proof above, not extrapolation from those finite checks, gives the result for arbitrary pole degrees.

Continuation: [PoleSeven.md](PoleSeven.md) excludes support size seven by an exact finite linear certificate and a paper Vieta obstruction, strengthening the bound to at least eight.
