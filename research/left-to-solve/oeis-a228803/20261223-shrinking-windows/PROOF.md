# Shrinking windows in A228803 with a prescribed residue pair and prefix

**Status:** Elementary paper proof of the theorem below, with a Lean 4.33.1 algebraic core and independent exact finite replay. This is not a proof of eventual coverage, not an OMA solution, and not a density-one estimate. No priority claim.

## Theorem

Write \(T_d=\left(\begin{smallmatrix}d&1\\1&0\end{smallmatrix}\right)\), \(T(w)=T_{w_1}\cdots T_{w_\ell}\). If \(T(w)e_1=(q,p)^t\), the fraction \([1;w]=(q+p)/q\) has reduced denominator \(q\). Fix:

- a positive modulus \(M\) and residues \((q_0,p_0)\) with \(\gcd(q_0,p_0,M)=1\);
- any finite prefix \(P\) over \(1,2\), including the empty prefix;
- an arbitrary fixed integer \(k\ge1\).

There is a \(C_M>0\) independent of \(P,k,q_0,p_0\). For all sufficiently large real \(X\), at least
\[
   c_{M,P,k}\frac{(\log X)^k}{\log\log X}
\]
distinct integers \(q\) in \([X,X(1+C_M/\log\log X)]\) have the form above with \(w\) beginning with \(P\), ending in \(2\), and \((q,p)\equiv(q_0,p_0)\pmod M\). Here \(c_{M,P,k}>0\) is effective; it may be chosen independent of the residue pair after taking the minimum over the finitely many pairs. The threshold can likewise be made uniform in the pair. If the wanted residues are those of the literal numerator of \([1;w]\), replace \(p_0\) by \(p_0-q_0\), which preserves primitivity.

This improves window width versus old fixed-ratio lower bounds such as the local Joint67, **not** its \(X^{443/834}\)-type count in the much wider window. It uses just \(k+1\) repeatable blocks instead of words of unrestricted design.

## 1. Positive finite routing; fixed prefix and suffix

Modulo any \(M\), the matrix of each digit is invertible, so its inverse is a positive power (or the empty power). In particular, positive words realize both
\[
  T_2T_1^{-1}=U(1)=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
  T_1^{-1}T_2=L(1)=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
\]
They realize \(U(c),L(c)\) for each \(c\) by taking powers. The same arithmetic works modulo \(p^2\) below. These elementary shears act transitively on primitive columns: lift a primitive pair to coprime integers \(x,y\). To do so choose \(y\) the residue representative \(1\le y<M\) or \(y=M\) for residue zero. If \(p\mid y, M\) then the first residue cannot be divisible by \(p\); for all remaining primes dividing \(y\) choose \(x\equiv q_0\pmod M\) to avoid zero modulo each \(p\) by CRT. Signed Euclidean steps on \((x,y)^t\) then use integer shears. Swaps with sign and the simultaneous sign change are products of shears: \(U(1)L(-1)U(1)=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) and its square is \(-I\). Thus a product of shears sends this coprime pair to \(e_1\) and invertibility gives the claimed transitivity. The trivial modulus is immediate as well.

As \(T(P)\) is invertible, choose a routing word \(W\) for which \(T(P)T(W)T_2e_1\) has the prescribed residues (both \((2,1)^t\) and the pulled-back target are primitive). Let \(v=T(W)T_2e_1\), a strictly positive column. Insert only blocks congruent to \(I\pmod M\) between \(P\) and \(W2\). This preserves the residues and endpoints. The columns are primitive over the integers since each digit matrix has determinant \(-1\). The ratio for the prefix is literal, not just a cylinder closure assertion; the terminating 2 also removes the usual terminal-1 ambiguity.

## 2. Arbitrarily many independent positive growth bases

Set \(s=k+1\). As the first two block matrices take \(T_1^{e_1}\), \(T_2^{e_2}\) with the least positive even exponents giving identity modulo \(M\). They are strictly positive, determinant one, and their Perron roots are the corresponding powers of \((1+\sqrt5)/2\) and \(1+\sqrt2\). Their fields have squareclasses \(5\) and \(2\). The use of \(e_1\) here as an exponent is independent of the standard basis column notation in Section 1.

To find any further positive determinant-one block, choose a fresh odd prime \(p\) not dividing the previously chosen discriminants. Modulo \(p^2\), realize \(U(p)L(1)\) by a positive word. Its trace is \(2+p\pmod{p^2}\), so its exact trace \(t\) has \(v_p(t^2-4)=1\). The word has even length since its determinant is \(1\pmod{p^2}\), and can be made of length at least two by appending a positive identity word modulo \(p^2\) if needed, preserving its trace residue. Every finite word of length at least two is a strictly positive matrix. Thus its Perron root \(\lambda>1\) is an algebraic integer, its conjugate is \(\lambda^{-1}\), and the field \(\mathbb Q(\sqrt{t^2-4})\) has a new prime in its squareclass. Finally raise the word matrix to its order modulo \(M\); this makes it the identity modulo \(M\), and does not change the quadratic field of its Perron root, as \(\lambda^n\ne\lambda^{-n}\) for positive \(n\).

Inductively the resulting field squareclasses are independent: in any nonsquareclass-trivial product, the last included new prime appears to odd exponent. Hence the compositum is a multiquadratic field of degree \(D=2^s\), with separate sign changes for each square root. This standard fact follows by induction: monomials in earlier square roots are a basis with distinct characters under the existing sign changes, so an element of that field whose square is rational must lie on one of the character lines and cannot have the next, independent squareclass. A sign change in just one field sends only the corresponding root to its inverse. Consequently the resulting Perron roots \(\Lambda_i>1\) are multiplicatively independent: a multiplicative relation and its one-coordinate conjugate imply \(\Lambda_i^{2n_i}=1\).

Write \(a_i=\log\Lambda_i\), \(a=a_1,b=a_2\). If \(d_i\) are integral and not all zero, \(z=\prod_i\Lambda_i^{d_i}\ne 1\) is an algebraic unit. With \(S=\sum_i|d_i|a_i\), every conjugate of \(z-1\) is at most \(2e^S\) in absolute value. Its nonzero integer norm therefore gives, whenever \(|\log z|\le1\),
\[
 |\log z|\ge e^{-1}|z-1|\ge e^{-1}2^{1-D}e^{-(D-1)S}. \tag{1}
\]
Only separation in this explicitly constructed positive family is used.

## 3. Elementary short-window phase estimate

The ratio \(\alpha=a/b\) is irrational. For each positive integer \(h\) take a nearest integer \(j\) to \(h\alpha\); \(j\ge0\). The numbers \(x=e^{ah}\), \(y=e^{bj}\) have distinct **integer** traces \(x+x^{-1}\), \(y+y^{-1}\), including \(j=0\). Indeed powers of each determinant-one matrix have integral trace; equal traces with \(x,y\ge1\) would imply \(x=y\), impossible by independence. The map \(t\mapsto t+t^{-1}\) on \([1,\infty)\) is increasing and 1-Lipschitz, so \(|x-y|\ge1\). Thus by the mean value theorem for \(\log\),
\[
 \|h\alpha\|\ \ge\ \frac{e^{-b/2}}{b}\,e^{-ah}=:c_0e^{-ah}. \tag{2}
\]
No linear-forms-in-logarithms theorem is needed.

For any integer \(Q\ge2\), the pigeonhole principle yields a reduced \(p/q\) with \(1\le q\le Q\) and \(|q\alpha-p|\le1/Q\) (division by a common factor only decreases the bound). By (2), \(q\ge\log(c_0 Q)/a\). For an arbitrary translated consecutive block of \(q\) iterates \(j\mapsto j\alpha\bmod1\), the points are within circular distance \(1/Q\le1/q\) of a shifted \(q\)-point uniform grid: compare only the increment from the block start, not its absolute index. Any arc of length \(0<\ell<1\) therefore contains at least \(q\ell-3\) orbit points: trim \(1/q\) from each endpoint and take at least \(q(\ell-2/q)-1\) grid points, using the trivial lower bound zero if the trimmed arc is empty. This counts even wraparound arcs.

## 4. Fit and count the exponents, then exclude actual integer collisions

Let \(M_i\) be the block matrices above, \(u_i=n_i a_i\), and \(\ell_0=e_1^tT(P)\). Their spectral projectors \(P_i\) for the Perron root have strictly positive entries. This follows from positive right and left eigenvectors of a positive two-by-two matrix. Their two distinct eigenvalues give the exact formula
\[
  M_i^{n_i}=e^{u_i}\{P_i+e^{-2u_i}(I-P_i)\}.
\]
The leading coefficient \(C=\ell_0P_1\cdots P_sv\) is positive. By expansion of the fixed number of factors, there is an effective constant \(K\) so that, for all sufficiently large \(\min_i u_i\),
\[
  \left|\log(\ell_0 M_1^{n_1}\cdots M_s^{n_s} v)
              -\log C-\sum_i u_i\right|
  \le K e^{-2\min_i u_i}. \tag{3}
\]
For instance bound the sum of absolute subleading coefficients after dividing by \(C\), then use \(|\log(1+t)|\le2|t|\) for \(|t|\le1/2\).

Put \(T=\log(X/C)\), \(\rho=1/(16s^2D)\), and \(\delta=16ab/\log T\). For each \(i\ne2\) restrict \(u_i\in[T/s,T/s+\rho T]\). For \(i=3,\dots,s\) there are \(\gg T\) choices each. Given these choices, the condition
\[
             T+2\delta\le \sum_i u_i\le T+3\delta \tag{4}
\]
is met by an integer \(n_2\) precisely when \(n_1\alpha\bmod1\) belongs to a specified arc of length \(\delta/b<1\). That \(n_2\) is unique and positive for large \(T\): the permitted \(u_2\) fall in \([T/s-(s-1)\rho T+2\delta,T/s+3\delta]\).

There are \(N\asymp T\) allowed successive \(n_1\); set \(Q=\lfloor N/2\rfloor\). By the phase estimate, \(q\ge(\log T)/(2a)\) eventually, so \(q\delta/b\ge8\). Every full block of \(q\) indices supplies at least \(q\delta/(2b)\) hits. At least \(N/2\) indices are covered by full blocks since \(q\le Q\). This gives \(\gg T/\log T\) choices per fixed \((n_3,\dots,n_s)\), or \(\gg T^{s-1}/\log T\) total.

For each valid tuple, \(\min u_i\ge T/(2s)\). The spectral error (3) is at most \(K e^{-T/s}\), much less than \(\delta\), so the integers lie in \([Xe^\delta,Xe^{4\delta}]\). Since \(\log T\ge\tfrac12\log\log X\) eventually and \(e^{4\delta}\le1+8\delta\) for sufficiently small \(\delta\), one may take \(C_M=256ab\).

Finally, if two selected tuples differed, their log-leading terms differ by \(\log z\) with \(d_i=n_i-n_i'\), nonzero by independence. By (4) the difference is at most \(\delta<1\). For each \(i\ne2\), variation is at most \(\rho T\); for \(i=2\), variation is at most \((s-1)\rho T+\delta\). Thus
\[
 (D-1)S \le (D-1)(2(s-1)\rho T+\delta)\le T/(8s)+O_s(1).
\]
Equation (1) forces separation \(\gg_s e^{-T/(8s)}\), larger than the sum of their errors in (3). Their actual denominators cannot coincide. Because \(T\sim\log X\) and \(s-1=k\), this completes the proof with the stated count. No finite arithmetic test is used to extrapolate the limiting estimate.

For the first nontrivial choice of three fixed fields, the literal word \(1122\) gives \(\begin{smallmatrix}12&5\\7&3\end{smallmatrix}\), trace \(15\) and discriminant \(221=13\cdot17\). Already those three blocks yield a quadratic-logarithmic count (up to the \(\log\log X\) factor), inside shrinking multiplicative windows and with prescribed residues.
