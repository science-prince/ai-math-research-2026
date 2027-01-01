# MO 330240 · Uniform pair condition and a norm descent that does not preserve the kernel

**Unfinished structural supplement** · Wider / dot+GPT6.2Sol(max) · 2026-12-31. The quantitative bound remains [at least 750 highest-order poles](PoleMoments.md). This supplement neither proves rational injectivity nor reaches the original problem or official leaf. No Lean/stock/official submission.

Official exact target checked at [8b7db56f](https://github.com/lefttosolve2/open-math-agents/tree/8b7db56fc4cd496fb543f88111d576205df0aab3): unchanged parent blob `5e72402ccb382d71b769598a908bf71652ca389c`; no exact proof, next reduction or matching open PR found.

## 1. The base graph has no finite nonempty closed set

Use the [prior base graph and rational pole criterion](README.md) over \(k=\overline{\mathbb F}_2\), with nonzero vertices and adjacency \((x+y)^3=xy\). Put \(f(v)=v^3+v=v(v+1)^2\), \(g(v)=v^3+v^2=v^2(v+1)\). Apart from their common zeros \(0,1\), their values are adjacent. Conversely the parameter \(v=y/(x+y)\) realizes each ordered edge as \((f(v),g(v))\).

Suppose \(U\subset k^\times\) were finite, nonempty, and contained all neighbors of each of its vertices. Put \(P(X)=\prod_{u\in U}(X+u)\). Then \(f(v)\in U\) iff \(g(v)\in U\), by symmetry and closure. Both cubics have simple nonzero fibers: their derivatives are \((v+1)^2\) and \(v^2\), respectively, and the critical values are zero. It follows that \(P(f(v))\) and \(P(g(v))\) are monic polynomials of the same degree with exactly the same simple roots, hence equal. But at \(v=0\), putting \(r=\operatorname{ord}_0(P-P(0))>0\), the orders above the common value \(P(0)\) are \(r\) and \(2r\), a contradiction. This is a direct specialization of crossed ramification and uses no result about intersections of arbitrary completed fields.

Let \(S\) be the support of any nonzero finite vector \(d\) satisfying \(\sum_{s\sim x}(x+s)d_s=0\), and let \(P_2,T\) be the number of pair checks and the set of triple checks respectively. No check has exactly one active neighbor. If there were no pair check, every check meeting \(S\) would have all its neighbors in \(S\), making \(S\) together with its neighbors a finite closed set. Therefore \(P_2>0\), and
\[
 3|S|=2P_2+3|T|\quad\Longrightarrow\quad P_2\ge3,\qquad |T|\le |S|-2 .
\]
Also \(T\ne\varnothing\) by [unweighted injectivity](PoleSupport.md), or all neighbor counts into \(S\) would be even. Another consequence is that \(d\) and \(s\,d_s\) cannot both be weighted kernel vectors: at any pair check the two equations would equate two nonzero terms, then require the support positions to coincide. Hence on a fixed finite set \(S\), its kernel space and its diagonal \(s\)-multiple have zero intersection and its dimension is at most \(|S|/2\).

## 2. The norm strictly shrinks the highest-order support

In variables \(s=f(v),\,y=g(v)\), write \(D(y)=B(y)/y\) as in the affine criterion for \(T_2\). At a nonzero finite base vertex \(x\), the three \(s=x\) branches are unramified and their \(y\)-values are the three distinct nonzero neighbors. If \(D(y)\) has highest finite nonzero pole order \(j\ge1\) with support \(S\), the norm
\[
 N(s)=\operatorname{Norm}_{k(v)/k(s)} D(y)
\]
has a pole of order \(3j\) at \(x\) exactly when \(x\in T\): the norm locally multiplies the three branch elements, so orders add; replacing even one top-order pole by a smaller pole (or regular value) gives order less than \(3j\). There are no higher orders at nonzero finite \(x\). For a kernel solution this gives a strictly smaller nonempty set \(T\) at the new top order, with \(|T|\le |S|-2\). It does not, by itself, produce another kernel vector.

In fact the natural norm construction **cannot** close on the kernel in the normalized simple-pole case. Start with the phase-specialized support lifts \(a_s^3=s\), \(d_s=1/a_s\) from [PoleMoments.md](PoleMoments.md), and use its associated simple-pole representative
\[
 B(Y)=\sum_{s\in S}\frac{s^3}{a_s(Y+s)},\qquad D(Y)=B(Y)/Y .
\]
At a triple check \(x\), write the three lifts as \(a,b,c\). The three numbers \((x+a^3)/a,(x+b^3)/b,(x+c^3)/c\) sum to zero and are nonzero cube roots of \(x\), so are distinct and have product \(x\). Their numerators have product \(F_x(x)=x^2\), hence \(abc=x\). The residues of the three functions \(D(y)\) as functions of \(s\) at \(s=x\) are \(x^2/a,x^2/b,x^2/c\). Indeed the residue in \(y\) at \(y=a^3\) is \((a^3)^2/a\); multiplication by \(ds/dy=(x/a^3)^2\) gives the asserted branch residue. Therefore the leading order-three coefficient of \(N(s)\) at \(x\in T\) is \(x^6/(abc)=x^5\).

For \(r=1,2,3\), set \(B_r(s)=s^rN(s)\), \(b_r(z)=B_r(1/z)\). These are regular at \(z=0\): \(D(y)=O(y^{-2})\) and \(y\) and \(s\) have equal pole order three at the unique place above infinity, hence the norm is \(O(s^{-6})\). If a \(b_r\) were a kernel element, the leading-pole criterion at order three would force the weight vector on \(T\) to be \(d'_x=x^k\) with \(k=r-2\), as the leading coefficient \(x^{5+r}\) is divided by \(x^{2\cdot3+1}\). This cannot happen. At its required pair check \(q\), equality \((q+x)x^k=(q+y)y^k\) cubed and the base edge equations yield \((x/y)^{3k+1}=1\). For \(k=-1,0,1\), the exponent is \(-2,1,4\); in characteristic two this forces \(x=y\). More generally the same obstruction holds for any integer \(k\) with \(|3k+1|\) a power of two.

For clarity, applying the norm to \(D\) and treating the result as a new \(D\) is the case \(r=1\) (one multiplies by \(s\) to recover a \(B\)). The result does not address taking the norm as \(B\) directly (\(r=0\)) or arbitrary corrective factors. It proves strict top-order support shrinkage, and separately proves failure of the three tested natural kernel transfers, not inductive descent for the original problem.

The independent local audit [PoleNormAudit.js](PoleNormAudit.js) checks the order comparison for 510 polynomials over \(\mathbb F_2\), and direct field adjacency, residue products and pair obstructions in fields of orders 16, 64 and 256; see [the exact run](PoleNormAudit.log). These audits do not simulate a global kernel, nor replace the general proof.
