# Effective star-core stability for the tree Laplacian maximum

Let \(S_k(T)\) denote the sum of the \(k\) largest ordinary Laplacian eigenvalues of a finite simple tree. Fix \(k\ge2\) and put
\[
 C=10k^2,\quad B=64k(k+1)C^3,\quad L_0=C,\quad L_{i+1}=B(L_i+2),\quad
 N_k=\max\{C(L_k+1),8192k^3\}.
\]
**Theorem.** If \(n>N_k\), every \(n\)-vertex tree satisfying
\[
 S_k(T)\ge\max_{|U|=n}S_k(U)-\frac{k}{20n}
\]
has exactly \(k\) nonleaves, which induce a \(k\)-vertex star. In particular all maximizers have that form. The simpler sufficient condition \(n\ge(256000 k^8)^{k+1}\) is single exponential in \(O(k\log k)\). The enormous constants are not optimized; the tolerance is absolute for the Laplacian sum, not a relative error. This does not give an effective onset for the further peripheral balancing and exact rounding in [personal #332](https://github.com/science-prince/ai-math-research-2026/pull/332).

This improves the previously proved fixed-\(k\) star-core structure from an unspecified eventual threshold to a uniform explicit threshold, and adds a positive gap to **all** nonstar-core shapes at that threshold. The asymptotic expansion, the compactness-based existence theorem, and the \(k=5\) rounding in #332 are prior work. No priority claim. This is a paper theorem with a strictly checked arithmetic companion and an independent exact finite replay, not a Lean solution of the registered SDP identity.

## 1. Comparator and coarse nonleaf bound

Put \(\sigma=(k-1)+\sqrt{k-1}\). On a \(k\)-vertex star core choose positive bundle sizes \(m_i=D_i-1\), with integers \(D_i\) of sum \(n\) obtained by rounding \(n\alpha_i^*\), where \(\alpha_i^*=\sqrt{d_i}/\sigma\) and the \(d_i\) are core degrees. Round each coordinate within one of its target by floors and enough increments. For \(n>8192k^3\), all \(\alpha_i=D_i/n\) are at least \(\alpha_i^*/2\ge1/(4k)\) and \(D_i\ge2\).

For any \(k\)-vertex core with all \(m_i>0\), compress its leaf bundles onto the normalized uniform vectors. The remaining \(n-2k\) leaf contrasts are unit modes. With \(M=\operatorname{diag}(m_i)\), the \(2k\)-dimensional compression is
\[
 Q=\begin{pmatrix} L_{\rm core}+M&-\sqrt M\\-\sqrt M&I\end{pmatrix}.
\]
The inertia of \(Q-I\) is \(k\) positive and \(k\) negative by a shear eliminating its upper-left block (the off-diagonal block is invertible). Let \(\lambda_i\) be the \(k\) lower eigenvalues, all in \([0,1)\), and let \(\nu_i\) be the eigenvalues of \(D^{-1/2}L_{\rm core}D^{-1/2}\), both ordered increasingly. With \(\delta(T)=n+2k-2-S_k(T)\), exactly \(\delta=\sum_i\lambda_i\). The Schur complement of \(Q-xI\) for \(0\le x<1\), congruence-scaled by \(D^{-1/2}\), is
\[
 D^{-1/2}L_{\rm core}D^{-1/2}-\frac{x}{1-x}I+
                 \frac{x^2}{1-x}D^{-1}.
\]
At \(x=\lambda_i\) its \(i\)-th smallest eigenvalue is zero, by inertia including the null multiplicity. Minmax bounds the diagonal correction between \(0\) and \(x^2/(1-x)\), since \(D_i\ge1\). Thus
\[
 \frac{\nu_i}{1+\nu_i}\le\lambda_i\le\nu_i,\qquad
 \delta\le\sum_i d_i/D_i .
\]
In particular the rounded comparator has \(\delta_\star\le2\sigma^2/n\) and the tree in the theorem has
\[
 \delta(T)\le 2\sigma^2/n+k/(20n)\le 8k^2/n<1.
 \tag{1}
\]
Indeed \(\sigma\le2(k-1)\). Nothing is initially assumed about the nonleaves of \(T\).

Write \(c\) for their number, let \(A\) be \(k\) vertices of largest full degree, and set \(r=e(T-A)\). The degree sum of \(A\) is at most \(n+k-2-r\). A component of \(T-A\) with \(v\) vertices and \(a\ge1\) edges to \(A\) contains at most \((v-1)+(a-1)\) full-tree nonleaves: when \(a\ge2\) the bound is at least \(v\), and when \(a=1\) there is an unattached internal leaf if \(v\ge2\) and no nonleaf if \(v=1\). Sum over components, using total attachment surplus \(k-1-e(T[A])\), to get \(c\le r+2k-1\). The induced nonleaf subgraph is a tree. Compress all true leaf bundles and discard off-diagonal edges among nonleaves but retain full diagonal degrees. The upper eigenvalue of a nonempty bundle block is at most its center's full degree plus one (positive semidefinite block with that trace); its lower eigenvalue is at most one. A nonleaf with no bundle gives just its degree, and contrasts give unit modes. Thus the top-\(k\) sum after discarding off-diagonals is at most the top-\(k\) degree sum plus \(k\). Restoring the off-diagonal nonleaf edges has norm at most \(\sqrt{2(c-1)}\) by Frobenius, so
\[
 S_k(T)\le n+2k-2-r+k\sqrt{2(r+2k-2)} .
\]
As in #332, if \(r\ge8k^2\), then \(2k^2(r+2k-2)\le4k^2r\le r^2/2<(r-1)^2\), contradicting (1). Hence \(r<8k^2\), \(c\le C\). A nonleaf with more than \(C\) genuine leaves must be in \(A\): outside \(A\), at least \(m_i-k>8k^2\) of its leaf edges would lie in \(T-A\). So at most \(k\) bundles have size more than \(L_0\).

## 2. Find an empty band, then separate the high eigenvalues

Because \(n>C(L_k+1)\), some bundle exceeds \(L_k\). Of the at most \(k\) bundles above \(L_0\), at least one lies beyond all \(k\) disjoint intervals \((L_i,L_{i+1}]\), \(0\le i<k\). Some interval is empty. Fix such an index and write \(L=L_i,\ H=L_{i+1}\). Call the \(s\) centers with bundle size greater than \(H\) high. Then \(1\le s\le k\), every remaining bundle is at most \(L\), and the residual forest \(U\) after removing high centers **and their genuine leaves** has at most \(V=C(L+1)\) vertices. Let \(W=C(L+2)\), so \(V+k\le W\). Write \(e_H=e(T[\mathrm{high}]),\ e_0=e(U)\), \(\ell=s-1-e_H\). Each component of \(U\) attaches to the high set at least once; it attaches at most once to each high vertex (otherwise a cycle), and its attachment counts \(a_F\) satisfy \(\sum_F(a_F-1)=\ell\). This follows by counting the edges of the tree with all the omitted high leaves deleted. Set \(A_U=L_U+\operatorname{diag}(b_v)\), where \(b_v\) counts high neighbors.

Compress only the high bundles. Keep the residual vertices individually, and include all high contrasts, which are exact unit modes. A high bundle block has upper root \(\beta_i\ge m_i\), lower root \(\gamma_i\le C/H\), and trace \(m_i+d_i+1\), where \(d_i\) is the degree in the nonleaf core (not its full degree). Indeed its determinant is \(d_i\le C\). A normalized lower vector's center coordinate has absolute value at most \(1/\sqrt H\): its first row says \((m_i+d_i-\gamma_i)x=\sqrt{m_i}y\), and \(d_i\ge\gamma_i\). The original off-diagonal coupling is only along nonleaf edges incident to the high set; its Frobenius norm is at most \(\sqrt{2(c-1)}\le C\).

Split the spectrum into the subspace of the \(s\) upper modes and its orthogonal complement:
\[
 \begin{pmatrix}P&Z\\Z^\top&Q_0\end{pmatrix}.
\]
Here \(\lambda_{\min}(P)\ge H-C\), \(\|Z\|\le C\), and \({\rm tr}(P)=\sum_i\beta_i\) because all inter-bundle edges are off diagonal. In \(Q_0\), the high-lower subblock has norm at most \(2C/H\): the original diagonal \(\gamma_i\) is at most \(C/H\) and the compressed inter-center adjacency contributes at most \(C/H\). The other diagonal block is \(A_U\oplus I\) (all contrasts); coupling between these blocks has norm at most \(C/\sqrt H\) since it uses just one small center coordinate, no contrast coordinate. Each residual component's largest Laplacian eigenvalue is at most its order by the complement identity; the added diagonal norm is at most \(k\) as it has at most \(k\) attachments. Thus \(\|Q_0\|\le V+2C\).

For any off-diagonal block of norm at most \(M_0\), Young's inequality gives a quadratic-form upper comparison replacing that block by additions \(\eta I\) and \((M_0^2/\eta)I\) to the two diagonal blocks. Here \(H\ge4(V+2C+1)\). Take \(M_0=C,\ \eta=4C^2/H\) on \(P\). Then \(Q_0+H I/4\) lies strictly below \(P+\eta I\), so the full top-\(s\) sum is at most \({\rm tr}(P)+4s C^2/H\). Further eigenvalues are bounded above by the corresponding eigenvalues of \(Q_0\) by compression interlacing. For \(Q_0\) take \(M_0=C/\sqrt H,\ \eta=1/2\) on the high-lower subspace. Its shifted block has top at most \(2C/H+1/2\le1\). The other block has enough unit contrast modes to fill all \(j=k-s\) places (one high bundle alone has \(>H-1\) contrasts). Therefore the top-\(j\) sum here is at most \(S_j(A_U\oplus I_j)+2jC^2/H\). This also covers \(j=0\) with \(S_0=0\).

The high full degree sum is \(n-1-e_0+e_H\), including their own leaf edges. Using \(\beta_i\le m_i+d_i+1\) and adding the two bounds gives the exact inequality
\[
 S_k(T)\le n+s-1-e_0+e_H+
        S_j(A_U\oplus I_j)+4k C^2/H.                  \tag{2}
\]
No spectral asymptotics are used here. Not shifting the entire lower block by \(H/4\) in the bound for the remaining eigenvalues is important; compression interlacing avoids that loss.

## 3. Quantitative residual gap, including a one-mode component

For a residual component \(F\) on \(v\) vertices with \(a\) high attachments, let \(A_F=L_F+\operatorname{diag}(b_v)\). Its budget for \(q\ge1\) selected modes is \(v-2+2q+a\). Set \(G=1/(4(k+1)W)\). For \(q\ge2\), the [2011 Fritscher–Hoppen–Rocha–Trevisan tree bound](https://doi.org/10.1016/j.laa.2011.01.036) together with Ky Fan subadditivity leaves a gap at least \((2q-2)/v\ge2/V\ge G\). For \(q=1,\ v=1\) the gap is one.

For \(q=1,\ v\ge2\), sign-switch the Laplacian by bipartition so \(A_F\) is nonnegative and irreducible. Let its unit positive Perron vector be \(x\), with eigenvalue \(\lambda\le v+a\), and gap \(\Delta=v+a-\lambda\). The switched Laplacian still has norm at most \(v\). Hence by its Rayleigh bound,
\[
 \Delta\ge\sum_{i\in F} b_i(1-x_i^2).
\]
If \(\Delta\ge1/2\) we are done. Otherwise any attached \(i\) has \(x_i^2>1/2\). Its row equation, using the internal degree \(d_i\ge1\), yields
\[
 \lambda\le d_i+b_i+\sqrt{d_i}\sqrt{(1-x_i^2)/x_i^2}
             \le 2d_i+a .
\]
As \(\lambda>v+a-1/2\), integrality implies \(2d_i\ge v\). Each neighbor \(u\) has \(\lambda x_u\ge x_i\) by its row equation. These \(d_i\) distinct coordinates give
\[
 \Delta\ge1-x_i^2\ge d_i x_i^2/\lambda^2
      \ge \frac{v}{4(v+a)^2}
      \ge \frac{1}{4(k+1)(V+k)}\ge G .
\]
The penultimate bound uses \(a\le k\), \(v\ge1\). This is what permits geometric, rather than repeated-power, hub bands.

If \(j\ge1\), at least one component or filler contributes a mode. Each active component contributes at least \(G\) less than its budget; each unit filler contributes one rather than its budget two. Inactive components have nonnegative unused budget \((v-1)+(a-1)\). Summing,
\[
 S_j(A_U\oplus I_j)\le e_0+\ell+2j-G .
\]
In (2), \(E=4kC^2/H=1/[16(k+1)W]=G/4\). Also \(n>C(L_k+1)\ge C(H+1)>64k^2(k+1)W\), since \(H=64k(k+1)C^3(L+2)\) and \(C^3\ge k\). Thus (1) gives \(\delta(T)<1/[8(k+1)W]=G/2\). On the other hand inserting the residual budget in (2) gives \(\delta(T)\ge G-E>G/2\). Contradiction. We must have \(s=k\). Now \(j=0\), and (2) gives \(\delta(T)\ge e_0+\ell-E\). The same bound on \(\delta\) forces the nonnegative integer \(e_0+\ell\) to be zero. So the high set is connected, the residual has no internal edges and every residual vertex attaches exactly once. Together with the omitted genuine high leaves, this shows that the high set, and **only** that set, comprises all nonleaves of \(T\). Every such nonleaf has a nonempty genuine leaf bundle.

## 4. Quantitative comparison eliminates every nonstar core

Return to the Schur comparison in §1. At a tree satisfying (1), \(\delta<1/2\) by the actual \(n\) bound; then \(\nu_i\le\lambda_i/(1-\lambda_i)\le2\lambda_i\). Set \(A_{\rm core}=\sum_i d_i/\alpha_i=n\sum_i\nu_i\); it satisfies \(A_{\rm core}\le16k^2\). Since \(\lambda_i\ge\nu_i/(1+\nu_i)\ge\nu_i-\nu_i^2\),
\[
 \delta\ \ge\ A_{\rm core}/n-(A_{\rm core}/n)^2
 \ \ge\ (\sum_i\sqrt{d_i})^2/n-256k^4/n^2.
\]
The last minimum follows by Cauchy–Schwarz. The rounded star comparator instead satisfies
\[
 \delta_\star\le\frac{\sigma^2}{n}
   +\frac{\sigma^2}{n}\sum_i\frac{(\alpha_i-\alpha_i^*)^2}{\alpha_i}
   \le\frac{\sigma^2}{n}+\frac{16k^4}{n^3}.
\]
The identity for the allocation gap follows by expanding the square, using \(\sum\alpha_i=\sum\alpha_i^*=1\), and the final bound uses \(|\alpha_i-\alpha_i^*|\le1/n\), \(\alpha_i\ge1/(4k)\) and \(\sigma\le2k\).

There are no nonstar cores for \(k=2,3\). For \(k\ge4\) a nonstar has at least two degrees above one. Among all such positive integer degree tuples of sum \(2k-2\), the smallest sum of square roots occurs at \((k-2,2,1,\dots,1)\): transfer one unit of excess from any smaller degree to the largest while preserving two entries above one, until exactly that list remains. Concavity gives the decrease per transfer. Relative to the star tuple, the difference is
\[
 \sqrt2-1-(\sqrt{k-1}-\sqrt{k-2})
 \ge 2\sqrt2-1-\sqrt3>1/20 ,
\]
using \(\sqrt2>7/5,\ \sqrt3<7/4\). The sums of square roots are each at least \(k\), giving a squared gap \(>k/10\). A nonstar core thus has
\[
 \delta-\delta_\star> \frac{k}{10n}-\frac{256k^4}{n^2}-\frac{16k^4}{n^3}
                    >\frac{k}{20n},
\]
where \(n>8192k^3\) makes the two error terms after multiplication by \(n\) at most \(k/32\) and \(k/64\). This contradicts the near-optimality hypothesis, because the rounded comparator itself is a tree. The coarse explicit condition follows from \(B\le128000k^8\), \(L_{i+1}+2\le 2B(L_i+2)\) and \(C(C+2)<256000k^8\).

## Verification boundary

The argument uses classical spectral minmax, interlacing, Schur complement, the tree bound and Perron–Frobenius on paper. Fourteen Lean 4.33.1 arithmetic declarations verify cardinality budget identities, degree and residual-gap comparisons, a cleared Young identity, and the squared star gap. The full tree spectral theorem is **not** kernel-formalized. A separate exact rational replay checks the finite residual inequality on all labeled trees through order five with up to three attachments, and tests the two-scale spectral bound on large-order examples by generalized quotient inertia; these are supporting checks, not substitutes for the arguments for arbitrary \(k,n\).

The original question is [MO 132405](https://mathoverflow.net/questions/132405/optimization-over-spectral-laplacian-in-cycles-and-trees). Prior archived scope checks show that the registered problem is an SDP identity for a specified graph. We make no fresh live status claim and do not submit against it. The unrelated exact \(k=2\) maximizer is classical [Guan–Zhai–Wu (2014)](https://doi.org/10.1186/1029-242X-2014-242). The comparator, residual-edge estimate, nonquantitative ultimate shape and higher-order allocation analysis are credited to #332; the effective argument and the uniform tolerance are the distinct claims here.
