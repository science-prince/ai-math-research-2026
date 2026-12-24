# A star core for the fixed-\(k\) extremal tree Laplacian problem

**Related to [MathOverflow 132405](https://mathoverflow.net/questions/132405/optimization-over-spectral-laplacian-in-cycles-and-trees), original tree-maximization reading.** This is a paper proof with a strictly Lean-checked arithmetic companion, not the official problem's Lean proof. The registered \(\texttt{mo-132405}\) target is a Ky Fan SDP identity for a fixed arbitrary graph, not the maximization over trees. A prior project audit recorded its separate upstream disposition; this packet makes no new assertion about live status, acceptance, or scoring.

Let \(S_k(T)\) be the sum of the \(k\) largest ordinary Laplacian eigenvalues of a finite simple tree \(T\). With \(k\ge2\) fixed, write
\[
s_k=(k-1)+\sqrt{k-1}.
\]
For all sufficiently large \(n\), **every \(n\)-vertex maximizer** of \(S_k\) has exactly \(k\) nonleaves, inducing the \(k\)-vertex star. If the core degree at \(i\) is \(d_i\) and \(m_i\) pendant leaves are attached to \(i\), then
\[
m_i+1=\frac{n\sqrt{d_i}}{s_k}+O_k(1).
\]
The \(k-1\) peripheral members of the core receive pendant counts differing by at most one. The extremal value satisfies
\[
\max_{|T|=n}S_k(T)
=n+2k-2-\frac{s_k^2}{n}+\frac{2s_k^3}{n^2}
+O_k(n^{-3}).
\]
The central core vertex therefore receives asymptotically \(1/(1+\sqrt{k-1})\) of all vertices as pendant leaves, versus \(1/(k-1+\sqrt{k-1})\) for each peripheral core vertex. For instance the optimal leading ratio of the central to each peripheral bundle is \(2:1\) at \(k=5\), not \(1:1\). The theorem is for fixed \(k\); it does not give a numerical cutoff or address \(k\) growing with \(n\).

## 1. Known ingredients and initial near-extremal construction

We use:
- The tree bound of Fritscher, Hoppen, Rocha and Trevisan (2011), Theorem 1.1:
  \[
    S_q(U)\le |U|-2+2q-\frac{2q-2}{|U|}
    \quad (1\le q\le |U|).
  \]
  See [the original paper](https://doi.org/10.1016/j.laa.2011.01.036) and the displayed equation (2) in [the authors' later preprint](https://arxiv.org/pdf/1205.6487#page=2).
- The Ky Fan variational identity and the minmax principle for a real symmetric matrix. In particular, its top-\(j\) sum is the maximum of the traces of its compressions to \(j\)-planes, and a perturbation of operator norm at most \(\epsilon\) changes this sum by at most \(j\epsilon\).
- The standard complement identity \(L_U+L_{\overline U}=vI-J\), implying \(\lambda_{\max}(L_U)\le v\).

For any fixed \(k\)-vertex tree \(H\), attach \(m_i\) new leaves at every core vertex \(i\), with each \(m_i\) proportional to \(n\). Compress the bundle of leaves at \(i\) to its unit uniform vector. Its orthogonal contrasts supply \(m_i-1\) eigenvalues equal to \(1\). With \(M=\operatorname{diag}(m_i)\) the matrix on the \(2k\)-dimensional complement is
\[
Q=\begin{pmatrix}L_H+M&-\sqrt M\\-\sqrt M&I\end{pmatrix}.
\tag{1}
\]
The matrix \(Q-I\) has exactly \(k\) positive and \(k\) negative eigenvalues: its quadratic form \(x^\mathsf T (L_H+M-I)x-2x^\mathsf T\sqrt M y\) becomes the cross-term form after an invertible shear in \(y\), since \(m_i>0\). Thus \(Q\) has \(k\) eigenvalues above \(1\) and \(k\) below \(1\). It is positive semidefinite because it is a compression of a graph Laplacian. Let the latter \(k\) eigenvalues be \(\lambda_i\), in increasing order. The sum over the whole \(T\) is \(2(n-1)\), so
\[
\delta=n+2k-2-S_k(T)=\sum_{i=1}^k\lambda_i.
\tag{2}
\]
Let \(D=M+I\) and \(C=D^{-1/2}L_H D^{-1/2}\), with eigenvalues \(\nu_i\) in increasing order. At any \(0\le x<1\), Schur complementation of \(Q-xI\) on its lower block and congruence by \(D^{-1/2}\) give
\[
F(x)=C-\frac{x}{1-x}I+\frac{x^2}{1-x}D^{-1}.
\tag{3}
\]
Negative and zero inertias agree with those for \(Q-xI\), since the eliminated block is positive definite. In particular, at \(x=\lambda_i\) the \(i\)-th smallest eigenvalue of \(F(x)\) is zero, also for repeated eigenvalues (the multiplicity is the null inertia and the negative inertia counts strictly smaller values). By the minmax bound for \(C+x^2D^{-1}/(1-x)\), there is then \(u_i\in[0,\max_j D_j^{-1}]\) such that
\[
\nu_i(1-\lambda_i)=\lambda_i-u_i\lambda_i^2.
\tag{4}
\]
When \(\lambda_i=0\), \(\nu_i=0\) and \(u_i=0\) works. Since \(0\le u_i\le1\), (4) implies \(\nu_i/(1+\nu_i)\le \lambda_i\le\nu_i\). Thus any such proportional construction has \(0\le\delta\le\operatorname{tr}C=\sum_i d_i/D_i=O_k(1/n)\). It follows that maximizers have \(S_k(T)\ge n+2k-2-O_k(1/n)\). We cannot assume a priori that those maximizers are a core-and-leaves construction.

## 2. A uniform residual-edge bound for arbitrary trees

Let \(A\) be any choice of the top \(k\) vertices by full degree, \(r=e(T-A)\), and \(c\) the number of nonleaves. The sum of the full degrees of \(A\) is \(n-1-r+e(T[A])\le n+k-2-r\). For each component \(U_\ell\) of \(T-A\) let \(v_\ell\) be its size and \(a_\ell\ge1\) the number of its attachment edges to \(A\). The forest edge count gives
\[
\sum_\ell(v_\ell-1)=r,\qquad
\sum_\ell(a_\ell-1)=k-1-e(T[A]).
\tag{5}
\]
The full-tree nonleaves in \(U_\ell\) number at most \((v_\ell-1)+(a_\ell-1)\). Indeed, when \(a_\ell\ge2\) this upper bound is at least \(v_\ell\). When \(a_\ell=1\), either \(U_\ell\) is a singleton leaf or one of its at least two internal leaves has no attachment to \(A\). Therefore \(c\le r+2k-1\).

For \(n\ge3\) all leaves have nonleaf neighbors and the induced nonleaf subgraph is itself a tree. Compress each genuine nonempty leaf bundle, leaving only unit eigenvalues on its contrasts. On the remaining space, ignore adjacency edges between nonleaves, without changing the full degrees on the diagonal. The result has one block \(\left(\begin{smallmatrix}b_i&-\sqrt{m_i}\\-\sqrt{m_i}&1\end{smallmatrix}\right)\) for each nonleaf with \(m_i>0\), where \(b_i\) is its full degree, and one \(b_i\) scalar for each other nonleaf. The larger eigenvalue of each block is between \(b_i\) and \(b_i+1\) (Rayleigh, then nonnegative determinant and trace); the smaller is at most \(1\) (Rayleigh). Consequently the top-\(k\) sum of the modified matrix, including the contrasts, is bounded by the top-\(k\) full-degree sum plus \(k\). To see this directly, pair every block's upper root or scalar to its nonleaf degree plus one, and pair the lower roots and the unit contrasts to the available leaf degrees plus one; the number of these latter values is exactly the number of leaves. Restoring adjacency of the \(c\)-vertex core perturbs the operator by at most its Frobenius norm \(\sqrt{2(c-1)}\). This proves
\[
S_k(T)\le n+2k-2-r+k\sqrt{2(r+2k-2)}.
\tag{6}
\]
For any \(T\) with \(S_k(T)\ge n+2k-3\), necessarily \(r<8k^2\): if \(r\ge 8k^2\), then
\(2k^2(r+2k-2)\le4k^2r\le r^2/2<(r-1)^2\), contradicting (6).

## 3. Finite residual argument forces exactly \(k\) connected hubs

Consider any sequence of trees \(T_n\) whose orders \(n\) tend to infinity and with \(S_k(T_n)=n+2k-2-o(1)\). By (6) their nonleaf cores have bounded order. Pass to a subsequence with the same labeled core and, by finite diagonal selection, every true leaf-bundle multiplicity either fixed or tending to infinity. Let \(H\) be the vertices with diverging bundles and \(s=|H|\ge1\), since the total order tends to infinity. In fact \(s\le k\). Otherwise at least one diverging hub is outside the chosen top-\(k\) set \(A\) for each tree; since at most \(k\) of its leaves lie in \(A\), \(r=e(T-A)\) would grow without bound. The complement \(U=T-H\) along this subsequence is now a **fixed finite forest**, including all fixed bundles. It is important to pass to the subsequence before assuming \(U\) finite and fixed.

Let \(A_U=L_U+\operatorname{diag}(b_v)\) where \(b_v\) counts neighbors in \(H\). Write \(e_0=e(U)\), \(e_H=e(T[H])\) and \(\ell=s-1-e_H\). By (5) with \(H\) in place of \(A\), \(\ell\) is the sum of \(a_\ell-1\) across exterior components. Compress only the diverging leaf bundles. Their contrasts again give unit eigenvalues; after this compression the dimension is fixed. Orthogonally diagonalize each individual \(2\times2\) bundle block. Its large root \(\beta_i\) tends to infinity and its small root tends to zero: the block's determinant is the bounded number of its nonleaf neighbors, and its trace is the full degree plus one. The leaf-coordinate of the large eigenvector is \(O(m_i^{-1/2})\) by its second-row equation, so the center-coordinate of its orthogonal small eigenvector is also \(O(m_i^{-1/2})\).

In the resulting splitting into \(s\) large bundle modes and their fixed-dimensional complement the full compressed matrix is
\[
\begin{pmatrix} P_n & V_n\\ V_n^\mathsf T & B_n\end{pmatrix}.
\tag{7}
\]
Here \(\lambda_{\min}(P_n)\to\infty\), \(\operatorname{tr}P_n=\sum_{i=1}^{s}\beta_i\), \(\|V_n\|\le M_0\) for some fixed \(M_0\ge1\), and \(B_n\to 0_s\oplus A_U\). These claims follow since the off-block entries arise only from the fixed set of edges between the finite collection of core vertices and \(U\); every coupling using a small bundle mode at a center tends to zero. The \(s\) large eigenvalues have sum \(\operatorname{tr}P_n+o(1)\). In detail, Ky Fan gives the lower bound \(\operatorname{tr}P_n\). For the upper bound, set \(p_n=\lambda_{\min}(P_n)\) and apply the quadratic-form bound
\[
2|\langle x,V_n y\rangle|\le \eta \|x\|^2+(M_0^2/\eta)\|y\|^2
\]
with \(\eta=2M_0^2/p_n\). It gives a block-diagonal upper comparison; the block \(B_n+p_n I/2\) is strictly below the \(P_n+\eta I\) block for large \(n\), so the upper bound is \(\operatorname{tr}P_n+s\eta\). To control the other compressed eigenvalues, instead choose \(\eta=p_n/2\) and sandwich above and below by \(P_n\pm\eta I\) and \(B_n\pm(2M_0^2/p_n)I\). The \(P_n\) blocks go to infinity in both comparisons; hence all remaining eigenvalues converge, in order, to those of \(0_s\oplus A_U\). The separate unit eigenvalues from contrasts remain exact.

Put \(j=k-s\). Since \(\beta_i=b_i^\mathrm{full}+1+o(1)\), with \(\sum_i b_i^\mathrm{full}=n-1-e_0+e_H\), we obtain
\[
S_k(T)=n+s-1-e_0+e_H+S_j(A_U\oplus I_j)+o(1).
\tag{8}
\]
The zero block does not affect the top-\(j\) sum because at least \(j\) unit contrast eigenvalues are available for large \(n\).

For a component \(W\) of \(U\), with \(v\) vertices, \(e=v-1\) edges and \(a\) attachment edges, suppose it contributes \(q\ge1\) modes to \(S_j(A_U\oplus I_j)\). Then
\[
S_q(L_W+\operatorname{diag}(b))< e+2q+a-1.
\tag{9}
\]
For \(q\ge2\) the known 2011 bound and Ky Fan subadditivity prove this since the nonnegative diagonal term has trace \(a\) and the bound has the strictly positive correction \((2q-2)/v\). For \(q=1,v=1\), the eigenvalue is \(a<a+1\). For \(q=1,v\ge2\), the diagonal perturbation of the Laplacian is sign-conjugate by the bipartition to an irreducible nonnegative symmetric matrix. A unit top eigenvector of that matrix is positive in every coordinate by Perron–Frobenius; all squares are less than one. The conjugated vector has the same coordinate squares, so its diagonal Rayleigh contribution is strictly below \(a\), and its Laplacian contribution is at most \(v\). This gives \(v+a=e+2+a-1\) as the strict upper bound.

An inactive component consumes nonnegative budget \(e+a-1\); each unit filler contributes \(1<2\). Therefore when \(j>0\), summing (9) yields
\[
S_j(A_U\oplus I_j)<e_0+2j+\ell.
\tag{10}
\]
The gap is a fixed positive number on the chosen subsequence. By (8), (10) contradicts convergence to the ceiling \(n+2k-2\). So \(j=0\), and then (8) says the limiting gap is \(e_0+\ell\). The near-extremality implies \(e_0=\ell=0\). Thus \(H\) is connected, \(U\) has no internal edges, and every vertex of \(U\) attaches to exactly one hub (a second attachment would close a cycle through \(H\)). This proves every tree on the selected subsequence is a \(k\)-vertex core with true pendant leaves and each hub having a nonempty bundle once \(n\) is large enough.

If maximizers with a different shape existed for arbitrarily large \(n\), choose a sequence consisting solely of such exceptions and perform the preceding selection. Its resulting subsequence contradicts the choice of exceptions. This proves eventual valid core structure for **all** maximizers. No gap uniform in unconstrained residuals or bounds on their original size were assumed.

## 4. Uniform expansion, allocation, and comparison of cores

Return to (1)–(4) on a \(k\)-vertex core. The sharper identity
\[
\lambda_i-\nu_i+\nu_i^2=\nu_i(\nu_i-\lambda_i)+u_i\lambda_i^2
\]
follows directly from (4). Since \(0\le\nu_i-\lambda_i=\lambda_i(\nu_i-u_i\lambda_i)\le\nu_i^2\), it gives
\[
0\le\lambda_i-\nu_i+\nu_i^2\le\nu_i^3+u_i\nu_i^2.
\tag{11}
\]
In particular, (11) handles the sign and the order of the remainder even when eigenvalues collide.

For a putative optimum, each \(D_i\) is uniformly linear in \(n\). To quantify, let \(s_k=(k-1)+\sqrt{k-1}\) as above. On the star, round the ideal vector \(n\sqrt{d_i}/s_k\) to integers \(D_i\) summing to \(n\) (take floors and add one to the needed number of entries). For large \(n\), \(D_i\ge n\sqrt{d_i}/(2s_k)\ge2\). Its deficit is at most \(2s_k^2/n\) by (4). Hence at an optimum \(\delta\le2s_k^2/n\). For \(n\ge4s_k^2\) all its \(\lambda_i\le1/2\); by (4), \(\operatorname{tr}C=\sum_i\nu_i\le 2\delta\le4s_k^2/n\). In particular \(D_i\ge d_i n/(4s_k^2)\ge n/(4s_k^2)\). We can use the same \(c_k=1/(4s_k^2)\) in \(D_i\ge c_k n\) at the comparison star.

Write \(\alpha_i=D_i/n\) and \(C_\alpha=\operatorname{diag}(\alpha)^{-1/2}L_H\operatorname{diag}(\alpha)^{-1/2}\). On the compact simplex \(\alpha_i\ge c_k\), set \(P_k=(2k-2)/c_k\); then \(\nu_i\le P_k/n\) and \(u_i\le1/(c_kn)\). By (11), uniformly over all fixed-order core shapes and such allocations,
\[
\begin{split}
\delta &={A_H(\alpha)\over n}-{B_H(\alpha)\over n^2}+R,\qquad
0\le R\le {kP_k^2(P_k+1/c_k)\over n^3},\\
A_H(\alpha)&=\sum_i {d_i\over\alpha_i},\\
B_H(\alpha)&=\operatorname{tr}C_\alpha^2
=\sum_i {d_i^2\over\alpha_i^2}
 +2\sum_{i\sim j,\ i<j}{1\over\alpha_i\alpha_j}.
\end{split}
\tag{12}
\]
Here \(C=C_\alpha/n\); the off-diagonal sum counts each edge once with weight \(2\).

For each tree core let \(s_H=\sum_i \sqrt{d_i}\) and \(\alpha_i^*=\sqrt{d_i}/s_H\). The exact deficit identity is
\[
A_H(\alpha)-s_H^2
=s_H^2\sum_i\frac{(\alpha_i-\alpha_i^*)^2}{\alpha_i}.
\tag{13}
\]
Thus the minimum is \(s_H^2\) with unique allocation \(\alpha^*\). Among all positive integer degree lists with sum \(2k-2\), if two entries \(a,b>1\), then replacing them with \(1,a+b-1\) strictly decreases the sum of their square roots: compare the squared sums using \(ab>a+b-1\). This shows the degree multiset uniquely minimizing \(s_H\) has one degree \(k-1\) and all others \(1\), and only the star realizes that multiset as a tree. At \(k=2,3\) there is no nonstar competitor; for each fixed \(k\) with other competitors there is a positive gap in \(s_H^2\) to the finite set of other cores. Thus (12) and the rounded-star comparison force the optimum onto a star core for all sufficiently large \(n\).

Within that core, \(B_H\) is uniformly Lipschitz on the compact simplex. For the rounded comparator \(\widehat\alpha\), \(\|\widehat\alpha-\alpha^*\|_2\le\sqrt{k}/n\) and \(A_H(\widehat\alpha)-s_k^2=O_k(n^{-2})\) by (13). For an optimal \(\alpha\), put \(e=\|\alpha-\alpha^*\|_2\); from (13), \(A_H(\alpha)-s_k^2\ge s_k^2 e^2\). Optimality and (12) therefore imply
\[
s_k^2 e^2\le (\mathrm{Lip}(B_H))\, e/n+O_k(n^{-2}).
\tag{14}
\]
Solving this quadratic inequality for \(ne\) proves the uniform \(e=O_k(1/n)\). In particular the rounding cost of \(A\) is \(O_k(n^{-2})\), contributing only order \(n^{-3}\) to the deficit. Likewise \(B_H(\alpha)=B_H(\alpha^*)+O_k(1/n)\). Numerically explicit error constants (once in the eventual star regime) are available if desired: take \(L=2\sqrt{k}\,k(k-1)c_k^{-3}\) from the derivative bound in (12), \(E=kP_k^2(P_k+1/c_k)\), and \(G=k s_k^2/c_k+\sqrt{k}L+E\). Then (14) holds with \(G/n^2\) on the right in place of the big-O term, so \(e\le Z/n\) for \(Z=(L+\sqrt{L^2+4s_k^2G})/(2s_k^2)\). The absolute error at order \(n^{-3}\) in the extremal formula is at most \(s_k^2 Z^2/c_k+LZ+E\). The compactness proof, separately, did not specify a numerical onset for the star regime.

For the star, \(r=k-1,\ t=\sqrt r\), so \(s_k=r+t\). At \(\alpha^*\), the center contributes \(r\,s_k^2\) to the diagonal part of \(B_H\), peripheral vertices contribute \(r\,s_k^2\), and the \(r\) edges contribute \(2t\,s_k^2\). Thus \(B_H(\alpha^*)=2s_k^3\). Its coefficient in the **deficit** is negative by (12); its coefficient in \(S_k(T)\) is positive by (2).

## 5. Exact peripheral balancing for large \(n\)

This is a paper-only refinement; the spectral smoothness argument is not in Lean. For a fixed core and \(h=1/n\), continuously extend the deficit to the sum of the lower \(k\) eigenvalues of (1) with real \(m_i=\alpha_i/h-1>0\). The Schur and inertia identities remain valid, since the Schur complement of \(Q\) at \(0\) is \(L_H\). Set \(\lambda=h\xi\). Multiply the Schur pencil in (3), before the \(D^{-1/2}\) congruence, by \(1-\lambda\); the resulting determinant is
\[
p(\xi,h,\alpha)=
\det\!\left((1-h\xi)L_H-\xi\,\operatorname{diag}(\alpha)+h^2\xi^2 I\right).
\]
At \(h=0\) its \(k\) zeros are the eigenvalues of \(C_\alpha\), all bounded uniformly on \(\alpha_i\ge c_k/2\). Choose a single circle \(|\xi|=R_0\) enclosing them with room to spare. On that compact real simplex the determinant is bounded away from zero on the circle at \(h=0\), and this persists for small complex \(h\) and a fixed small complex neighborhood of the simplex by continuity. The sum of zeros inside the circle is given by the contour integral of \(\xi\,\partial_\xi p/p\). It is analytic in \(h,\alpha\), including at coalescing zeros; the number of zeros there is \(k\) by the argument principle. For small positive \(h\) these are exactly the small modes scaled by \(1/h\) by (3)–(4). Thus \(\delta(h,\alpha)=h A_H(\alpha)+O(h^2)\) with an \(O(h^2)\) bound also on its first two derivatives in \(\alpha\): differentiate the analytic contour integral on a smaller common neighborhood and use its uniformly bounded derivatives near \(h=0\). The Hessian of \(A_H\) has diagonal entries \(2d_i/\alpha_i^3>0\), so for large \(n\) the deficit is strictly convex along any peripheral-pair transfer segment on the compact simplex. It is invariant under exchanging these vertices. If two peripheral \(D_i\) differ by at least two, transferring one unit from the larger to the smaller moves strictly toward their average on this symmetric convex segment, strictly reducing the deficit. Hence all peripheral \(D_i\) differ by at most one. This gives, for sufficiently large \(n\), a bounded number depending only on \(k\) of central allocations to compare in (1): for each such central integer, the other allocations are fixed up to permutation.

## 6. Third-order lattice effect: an exact \(k=5\) example

One can also read the first integer-sensitive order. Put \(W_\alpha=\operatorname{diag}(1/\alpha_i)\) and write \(\lambda/(1-\lambda)=h\eta\), so \(\lambda=h\eta/(1+h\eta)\). The same Schur pencil is singular exactly when
\[
\det\!\left(\eta I-C_\alpha-\frac{h^2\eta^2}{1+h\eta}W_\alpha\right)=0.
\tag{15}
\]
Use the same fixed-radius contour (increase its radius if needed), sufficiently small \(h\), and denote this determinant by \(g_h\). On the contour \(\log(g_h/g_0)\) has its canonical small branch and equals
\[
-h^2\eta^2\operatorname{tr}((\eta I-C_\alpha)^{-1}W_\alpha)+O(h^3)
\]
by the matrix log-determinant power series, uniformly also on a small complex neighborhood of positive allocations. The sum of the enclosed \(\eta\)-zeros differs from \(\operatorname{tr}C_\alpha\) by the contour integral of \(\eta\,\partial_\eta\log(g_h/g_0)\), multiplied by \(1/(2\pi\mathrm i)\). Integrating by parts on the closed contour gives minus the integral of the logarithm. Expanding the resolvent on the contour, the coefficient of \(\eta^{-1}\) in \(\eta^2\operatorname{tr}((\eta I-C_\alpha)^{-1} W_\alpha)\) is \(\operatorname{tr}(C_\alpha^2W_\alpha)\). The second and third moments of the enclosed roots similarly differ from \(\operatorname{tr} C_\alpha^2,\operatorname{tr} C_\alpha^3\) by \(O(h^2)\). Using \(\lambda=h\eta-h^2\eta^2+h^3\eta^3+O(h^4)\) gives
\[
\delta=h A_H(\alpha)-h^2 B_H(\alpha)+h^3 J_H(\alpha)+O_k(h^4),\qquad
J_H(\alpha)=\operatorname{tr} C_\alpha^3+\operatorname{tr}(C_\alpha^2W_\alpha).
\tag{16}
\]
Analyticity gives the same uniform order after up to two derivatives in the allocation variables, though only the uniform value estimate is needed below.

For an optimal star write \(D_i=n\alpha_i^*+z_i\), with \(\sum_i z_i=0\) and \(z_i=O_k(1)\) already proved. Thus the coefficient of \(h^3\) in the deficit equals
\[
J_H(\alpha^*)+s_k^2\sum_i z_i^2/\alpha_i^*-\sum_i g_i z_i,\qquad
g_i=(\partial_i B_H)(\alpha^*),
\tag{17}
\]
up to an error \(O_k(h)\). The unconstrained real center of this positive quadratic on \(\sum z_i=0\) is
\[
\bar z_i=\frac{\alpha_i^*}{2s_k^2}
   \bigg(g_i-\sum_j\alpha_j^*g_j\bigg).
\]
In fact this gives the continuous optimum's \(O(1)\) correction to \(D_i\); (17) also shows that integer rounding minimizes the shifted quadratic to within \(O_k(1/n)\) of the lattice minimum. For the star,
\[
g_{\mathrm{center}}=-2s_k^3(t+1),\qquad
g_{\mathrm{peripheral}}=-2s_k^3(1+1/t).
\]
Consequently \(\bar z_{\mathrm{center}}=-(r-t)\) and \(\bar z_{\mathrm{peripheral}}=1-1/t\), where \(r=k-1,\ t=\sqrt r\). These are offsets before integer rounding, not a claim that separately rounding these coordinates always works.

As a consequence, when \(k=5\) and \(6\mid n\), **for all sufficiently large such \(n\)** the exact maximizer has center \(D_c=n/3-2\), and peripheral \(D\)'s
\[
(n/6,\ n/6,\ n/6+1,\ n/6+1)
\]
up to permutation. Indeed the leading allocation is \((1/3,1/6,1/6,1/6,1/6)\), so all five offsets \(z_i\) are integers. Up to an irrelevant constant and the positive factor \(s_k^2\), the completed-square objective in (17) is
\[
3(z_c+2)^2+6\sum_{i\ne c}(z_i-1/2)^2.
\]
Each peripheral term is at least \(6/4\), so the unique optimal orbit has \(z_c=-2\) and peripheral offsets \(0,0,1,1\). Every other integer profile has a strictly positive quadratic gap of at least \(3\) before the factor \(s_k^2\); the uniform \(O_k(h^4)\) remainder cannot change this for large \(n\). In particular, simply rounding the first-order allocation would choose the wrong star here.

## Scope

The \(k=2\) exact extremal balanced double star was already determined by [Guan–Zhai–Wu (2014)](https://doi.org/10.1186/1029-242X-2014-242); [Zheng–Li–Chang (2022)](https://journals.uwyo.edu/index.php/ela/article/download/7065/5887/12653) characterized further candidates in that case. The broad 2011 upper bound is cited input, not a claim of novelty. The present contribution is the fixed-\(k\) global eventual structure and the explicit two orders of the sharp deficit, for \(k\ge3\) beyond the classical double-star case; a limited prior-art search is not a priority determination. For the cycle side, ordinary Fourier diagonalization immediately gives the ordered eigenvalues \(2-2\cos(2\pi j/n)\) and their top-\(k\) sum; this is independent of the tree proof and not a new finding. The finite exceptional range below the eventual threshold, uniform growth in \(k\), and a Lean proof of the spectral or compactness arguments are not claimed.
