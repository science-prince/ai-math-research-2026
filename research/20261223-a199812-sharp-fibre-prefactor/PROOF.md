# Sharp largest fibre of ordinal-power bracketings

For a binary bracketing of \(n\) copies of \(\omega\), write its value as
\(\omega^{\omega^\beta}\), and let \(f_\beta(n)\) be the number of bracketings
with that label. Let \(M_n=\max_\beta f_\beta(n)\). Set
\[
 L=\log 2,\qquad u_0=(2\pi^2 n/L)^{1/3},\qquad
 c_*=3\,2^{-2/3}(\pi L)^{2/3}.
\]
Then
\[
 \boxed{M_n\sim \frac{L}{2n}\,4^n e^{-c_* n^{1/3}}.}
\]
Every maximizing label has hereditary height \(h\) satisfying
\(h+1=u_0+o(n^{1/6})\). A nearest-height pure tower attains the same
leading asymptotic, but this is **not** an assertion of exact eventual
maximization. The largest probability for one label among uniformly
random bracketings consequently is
\[
 (2L\sqrt\pi+o(1))\sqrt n\,e^{-c_* n^{1/3}}.
\]
The new theorem closes the factor-\(n\) gap in personal PR #351, including
the leading constant. It is about the largest fibre, **not** A199812's
already Lean-accepted registered count of distinct values. All
ordinal/series/limit arguments here are paper mathematics; Core.lean
checks specified discrete sublemmas only.

## 1. Fibre identities and a crucial positive factorization

The ordinal rules give \(\beta(\text{leaf})=0\) and
\(\beta(L^R)=\beta(L)+\omega^{\beta(R)}\). Read the right subtrees of the
left spine from inside to outside. In its raw label word, only the
weak right-to-left maxima survive in Cantor normal form; appending a
label erases exactly the suffix of strictly smaller labels. A word
normalizing to the nonincreasing list \(\beta=(a_1,\ldots,a_k)\)
has a unique decomposition into marks \(a_i\), each preceded by an
arbitrary block of labels below \(a_i\). This is a size-preserving
decomposition with one base leaf.

Write \(E_a(z)=\sum_n f_a(n)z^n\),
\(H_a(z)=\sum_{\gamma<a}E_\gamma(z)\), \(E_0=z\). For a first
child \(a\) and tail \(s\), this yields
\[
 E_{(a,s)}=\frac{E_a E_s}{1-H_a},\qquad
 H_{(a)}=\frac z{1-H_a}.
 \tag{1}
\]
The strict sublevel for the singleton \((a)\) consists precisely
of words all of whose raw labels are below \(a\). The second equality
thus includes the empty word (base leaf).

Put \(h(0)=1,\ h((a,s))=1+h(a)\).
For \(\tau_0=0,\ \tau_{j+1}=\omega^{\tau_j}\), the condition \(h(\gamma)\le j\)
is equivalent to \(\gamma<\tau_j\) by induction on the Cantor exponents.
Thus height is monotone in the ordinal order and \(B_j=H_{\tau_j}\) obeys
\[
 B_0=0,\quad B_j=\frac z{1-B_{j-1}},\quad
 B_j=\frac{zQ_{j-1}}{Q_j},\quad
 Q_0=Q_1=1,\quad Q_{j+2}=Q_{j+1}-zQ_j .
 \tag{2}
\]
The cap equivalence holds also for the raw left spine, as its maximum
label survives. In particular \(h(\beta)\le n\) whenever \(f_\beta(n)>0\).
The tower of height \(h\) is \(\tau_{h-1}\), with
\(E_{\tau_{h-1}}=z^h/Q_{h-1}\), by iterating (1).

Follow the first child on the normal-form tree of a height-\(h\) label.
There is one marked child \(a\) of each height \(j=1,\ldots,h-1\).
For that step write
\[
 H_a=B_{j-1}+R_a,\qquad
 \frac{1}{1-H_a}
 =\frac1{1-B_{j-1}}\frac1{1-R_a/(1-B_{j-1})}.
\]
Here \(R_a\) has nonnegative coefficients and no constant term: every
label of height below \(j\) is below \(a\). The second factor is a
nonnegative series, also realized by splitting an erased word into
its initial lower-height block and successive same-height marks with
lower-height blocks. The suffix factor \(E_s/z\) in (1) is likewise
nonnegative. Product telescoping in (2) proves
\[
 E_\beta=T_h G_\beta,\quad T_h=z^h/Q_{h-1},\qquad
 G_\beta=\prod_{\text{first-child steps}}
       \frac{E_s/z}{1-R_a/(1-B_{j-1})}
       \in\mathbb Z_{\ge0}[[z]] .
 \tag{3}
\]
Every statement in (3) is coefficientwise, including when \(\beta\)
and \(h\) vary.

## 2. Critical tilt, mass, and the high-branch penalty

Fix \(h\ge2\) and \(r=(4\cos^2(\pi/(h+1)))^{-1}\). The continuants
obey \(Q_j(z)=z^{j/2}U_j^{\rm Cheb}(1/(2\sqrt z))\) by recurrence,
where \(U_j^{\rm Cheb}(\cos t)=\sin((j+1)t)/\sin t\). All caps
\(B_j(r)\) for \(j\le h-1\) are finite, \(B_{h-1}(r)=1\),
and \(Q_{h-1}(r)=r^{(h-1)/2}\). These identities follow from the first
positive zeros of the displayed continuants, or by the recurrence
and the sine formula for the quotients. Hereafter all masses in this
section are evaluated at \(r\).

If \(\gamma\) belongs to cap \(j\le h-1\), put
\(\mathcal L_j(\gamma)=B_j-H_\gamma>0\) and
\(U_j(\gamma)=E_\gamma/\mathcal L_j(\gamma)\).
Two size-preserving injections (from #351) give
\[
 U_j(\gamma)\le r/B_j,\quad
 U_j((a,s))\le U_{j-1}(a)U_j(s).
 \tag{4}
\]
For the first, append an arbitrary cap-\((j-1)\) word to the spine of
a bracketing with label \(\gamma\); the result has label at least
\(\gamma\). The unique original prefix is recoverable because successive
partial ordinal sums strictly increase. The extra word contributes
\(1/(1-B_{j-1})\). For the second, form a raw word from a block of labels
below \(a\), a subtree of label at least \(a\) in cap \(j-1\), and a suffix
with its own spine label at least \(s\) in cap \(j\). The first mark
erases the lower block, and monotonicity of ordinal addition gives
a label at least \((a,s)\). The first label at least \(a\) identifies
the cut and both components. This yields
\(\mathcal L_j((a,s))\ge
\mathcal L_{j-1}(a)\mathcal L_j(s)/(1-H_a)\);
division using (1) proves (4). Exactly the suffix count bears the
base leaf, so no extra \(r\) arises.

For a label of precise height \(j\), induction in (4) gives
\(U_j\le Q_j(r)\), because \(U_1(0)=1,\ r/B_j=Q_j/Q_{j-1}\).
Hence for \(\beta=(a_1,\ldots,a_k)\) of height \(h\),
\[
 G_\beta(r)=
 \frac{U_{h-1}(a_1)}{Q_{h-1}(r)}
       \prod_{i=2}^k U_{h-1}(a_i) \le 1 .\tag{5}
\]
Each denominator in (3) indeed converges at \(r\): \(B_{j-1}<1\)
and \(H_a\le B_{h-1}-E_a<1\); all nonnegative suffix series lie
in finite cap \(h-1\).
If the root itself has at least two children, (5) already gives
\(G_\beta(r)\le r/B_{h-1}=r\).

For an internal first-child node of height \(j\ge2\) with nonempty
tail \(s\), the factor in (4) relative to the telescoping height
bound obeys
\[
 \frac{U_j(s)}{r/B_j}
 \ \le\
 \max\left\{\frac r{B_{j-1}},\ \frac{rB_j}{B_j-r}\right\}.
 \tag{6}
\]
For a nonfinite ordinal \(s\), its first child has label \(>0\), so
the second injection followed by the first on both factors bounds
the left side by \(r/B_{j-1}\). For a positive integer label \(s=k\),
we have \(E_k=r^{k+1},\ H_k=r+\cdots+r^k\). Its \(U_j(k)\)
is nonincreasing in \(k\): the ratio test is precisely
\((1-r)B_j\ge r\), valid by \(B_j\ge B_2=r/(1-r)\).
Cap \(j\ge2\le h-1\) ensures \(r<1\) in this situation.
Use \(k=1\) for the second term of (6).
Along a sequence \(h\to\infty,\ j\to\infty,\ j\le h-1\),
\(B_{j-1}(r)\ge B_{j-1}(1/4)=(j-1)/(2j)\) and
\(B_j(r)\ge B_j(1/4)=j/(2(j+1))\).
Both expressions on the right of (6) are at most \(1/2+o(1)\);
the second decreases with \(B_j\). Iterating (4) in (5), with
all the other relative factors at most 1, shows that a non-unary
node of height tending to infinity anywhere on the first-child
chain forces \(G_\beta(r)\le 1/2+o(1)\).

## 3. Uniform tower local estimate

For \(h\ge3\), factor \(Q_{h-1}(z)=\prod_{\ell=1}^{\lfloor (h-1)/2\rfloor}
(1-\lambda_\ell z)\), with \(\lambda_\ell=4\cos^2(\ell\pi/h)\)
in strictly decreasing order. Put
\[
 A_h=\prod_{\ell>1}(1-\lambda_\ell/\lambda_1)^{-1}
     =\frac4h\sin^2(\pi/h)\lambda_1^{(h-2)/2}.
\]
The second equality follows from the same sine identity:
\(A_h=-1/(z_*Q'_{h-1}(z_*))\) at \(z_*=1/\lambda_1\),
using \(d(1/(2\sqrt z))/dz=-1/(4z^{3/2})\).
For \(m\ge0\), exactly
\[
 [z^m]Q_{h-1}^{-1}
   =A_h\lambda_1^m\Pr(S'_h\le m),
 \tag{7}
\]
where \(S'_h\) is the sum of independent geometric variables on
\(\{0,1,\ldots\}\) with probabilities
\(\Pr(G_\ell=k)=(1-q_\ell)q_\ell^k,\ q_\ell=\lambda_\ell/\lambda_1\)
for \(\ell>1\). This follows by convolving the leading geometric
series against all the others. Moreover
\(-\log q_\ell\ge(\ell^2-1)\pi^2/h^2\) by integrating
\(2\tan t\ge2t\); thus \(\mathbb E S'_h=O(h^2)\) using
\(\sum_{\ell\ge2}1/(\ell^2-1)<\infty\).

Let \(T\) denote the random length at this tilt for the tower, i.e.
\(\Pr(T=m)=r^m[z^m]T_h/T_h(r)\).
Let \(\Lambda=2\pi^2\). Direct expansion gives
\[
 h^3 Q_{h-1}(r)A_h\longrightarrow\Lambda,\qquad
 \kappa_h h^3\longrightarrow\Lambda,\quad
 \kappa_h=-\log(\lambda_1 r)>0 .
\]
Indeed \(Q_{h-1}(r)A_h=(4/h)\sin^2(\pi/h)\sqrt r
(\lambda_1r)^{(h-2)/2}\), and expansion of the two cosines at
\(\pi/h,\pi/(h+1)\) gives the second limit. By (7),
\[
 \Pr(T=m)\le Q_{h-1}(r)A_h e^{-\kappa_h(m-h)}
                       \mathbf 1_{\{m\ge h\}} .
 \tag{8}
\]
Equality holds up to a factor \(1-o(1)\) uniformly for \(m/h^3\)
in a compact positive interval, because \(\mathbb E S'_h=O(h^2)\).
Also \(T/h^3\) converges to exponential of rate \(\Lambda\):
under the tilt the tower is \(h\) plus independent geometric
variables of ratios \(\lambda_\ell r\). The first rescales to
\(\operatorname{Exp}(\Lambda)\); the sum of the others has expectation
\(O(h^2)\) as \(\lambda_\ell r\le q_\ell\).
In particular (8) is a *uniform* local bound at every integer,
including lengths of order smaller than \(h^3\).

For a general \(\beta\) independent nonnegative decoration length \(Y\)
has probabilities \(r^m[z^m]G_\beta/G_\beta(r)\) by (3).
Then \(W=T+Y\) has the tilted length law for \(\beta\), and
\[
 \frac{r^n f_\beta(n)}{T_h(r)}
          =G_\beta(r)\Pr(W=n).
 \tag{9}
\]

## 4. Bounded-germ subsequences and the local limit

Suppose the heights of all non-unary first-child nodes are bounded by
a fixed \(d\), allowing \(d=1\) for a pure tower. For \(h>d\), \(\beta\)
is an \((h-d)\)-fold unary lift of a height-\(d\) seed \(\delta\).
The seed may vary with \(h\). Set \(l=h-d,\ A(z)=H_\delta(z)\).
Iterating (1), or using the seeded continuant recurrence, gives
\[
 E_\beta(z)=\frac{z^l E_\delta(z)}{Q_l(z)-A(z)Q_{l-1}(z)} .
 \tag{10}
\]
In fact the denominator has initial values \(1,1-A(z)\) and the
same recurrence as \(Q\). The successive ratios encode
\(H\mapsto z/(1-H)\), which proves (10).

Take a subsequence on which \(H_\delta(1/4)\to A_*\) and
\(G_\beta(r)\to K\in[0,1]\). Equicontinuity of \(H_\delta,E_\delta\)
near \(1/4\) is uniform in these seeds: their nonnegative coefficients
are bounded by those of \(B_d\), which is analytic on a fixed larger
disk. The limit satisfies
\[
 \frac{d-1}{2d}\le A_*\le \frac{d}{2(d+1)},\qquad
 \eta=\frac{d-2(d+1)A_*}{1-2A_*}\in[0,1].
 \tag{11}
\]
For \(z_s=r e^{-s/h^3}\) with fixed \(s\ge0\), write
\(z_s=(4\cos^2\theta_s)^{-1}\) for sufficiently large \(h\).
Expanding \(d\log z/d\theta=2\tan\theta\) at \(\pi/(h+1)\) gives
\(\theta_s=\pi/h-(\pi+s/(2\pi))/h^2+O_s(h^{-3})\).
The denominator of (10) divided by \(z_s^{l/2}\) is
\[
 \frac{\sin((l+1)\theta_s)
       -(H_\delta(z_s)/\sqrt{z_s})\sin(l\theta_s)}
      {\sin\theta_s}
 \ \longrightarrow\
 d-2(d+1)A_*+(1-2A_*)s/\Lambda=:D(s).
 \tag{12}
\]
The sine factors divided by \(\sin\theta_s\) tend to \(d+s/\Lambda\)
and \(d+1+s/\Lambda\), respectively. In (10),
\(T_h(r)=r^{(h+1)/2}\), so (12) at \(s=0\) also gives the exact
identity \(G_\beta(r)=r^{-(d+1)/2}E_\delta(r)\) divided by the
rescaled denominator on the left of (12).

If \(K=0\), (8) immediately bounds (9) by \(o(h^{-3})\).
Otherwise:
* If \(\eta>0\), both \(D(0)>0\) and \(K>0\) ensure \(E_\delta(r)\)
  is bounded away from zero. Thus equicontinuity gives
  \(E_\delta(z_s)/E_\delta(r)\to1\).
  The Laplace transforms of \(W/h^3\) tend by (10) to
  \(D(0)/D(s)=a/(a+s)\) with \(a=\Lambda\eta\), since
  \((z_s/r)^{l/2}\to1\). Dividing by the positive tower transform
  shows that \(Y/h^3\) converges weakly to
  \(\eta\delta_0+(1-\eta)\operatorname{Exp}(a)\).
  Here \(\delta_0\) denotes a point mass: the mixture's Laplace
  transform is exactly \((a/(a+s))((\Lambda+s)/\Lambda)\),
  so the usual Laplace continuity theorem applies.
* If \(\eta=0\), \(D(0)=0<D(s)\) for every \(s>0\);
  \(0\le E_\delta(z_s)/E_\delta(r)\le1\) suffices to show the
  Laplace transform of \(W/h^3\) tends to zero for every \(s>0\).
  The tower transform stays positive, so for bounded \(x\),
  \(\Pr(Y/h^3\le x)\le e^{sx}\mathbb E e^{-sY/h^3}\to0\).
  This covers even highly variable germs approaching the full cap.

Now take integers \(n_h\) with \(n_h/h^3\to x>0\).
From (8) and convolution, for \(\eta>0\) we get
\[
 \limsup h^3\Pr(W=n_h)
 \le \Lambda\int_{[0,x]}e^{-\Lambda(x-y)}
             d\bigl(\eta\delta_0+(1-\eta)\operatorname{Exp}(a)\bigr)(y)
 = \Lambda\eta e^{-a x}.
 \tag{13}
\]
There is no atom at \(x>0\), so weak convergence applies to the
bounded integrand with its one endpoint jump. More explicitly,
\(\kappa_h h^3\to\Lambda\) makes the exponential weights uniform
on \(0\le y\le n_h/h^3\), and fixed cutoffs \(x\pm\epsilon\)
sandwich the moving endpoint; let \(\epsilon\downarrow0\).
The integral evaluates directly, also when \(\eta=1\).
For the matching lower bound, integrate only over \(y\le x-\epsilon\)
so the tower length is at least \(\epsilon h^3/2\); then (7) has
uniform relative error \(o(1)\). Again send \(\epsilon\downarrow0\).
For \(\eta=0\), (8) and the vanishing bounded-\(Y\) probability give
\(h^3\Pr(W=n_h)\to0\). In particular this proof controls the local
probability; a weak-limit claim for \(W\) alone would not suffice.

For instance, for a fixed positive integer seed \(k\) at height 2,
\(\eta=6/(4^k+2)\) and \(K=1\). The former follows by summing
\(H_k(1/4)\); the latter by the limit identity following (12),
since \(E_k(1/4)=4^{-(k+1)}\) and \(D(0)=2\cdot4^{-k}\).
These give genuinely different exact leading local profiles for
\(k=1,2,\ldots\), despite equal asymptotic critical masses.

## 5. Optimize, allowing varying maximizing labels

For a tower with \(h\) a nearest integer to \(u_0\), (7) gives
\(f_{\tau_{h-1}}(n)\sim A_h\lambda_1^{n-h}\), since \(n\asymp h^3\).
This is
\[
 (1+o(1))\frac{\pi^2}{h^3}\,4^n e^{-F(h)},\qquad
 F(u)=uL+\pi^2 n/u^2 .
\]
The exponent error is \(O(n/h^4+1/h)=o(1)\).
The minimum of \(F\) is \(F(u_0)=c_*n^{1/3}\); integer rounding
has \(o(1)\) effect. This proves the desired lower bound.

For any height-\(h\) fibre, (5) gives the coarse estimate
\(f_\beta(n)\le r^{(h+1)/2-n}\). Set \(u=h+1\). With \(h\le n\)
and \(-2\log\cos(\pi/u)\ge\pi^2/u^2\), we get
\[
 r^{u/2-n}\le 4^n \exp(-F(u)+\pi^2/(2u)).
\]
A maximizing sequence must therefore have \(F(u)-F(u_0)\le\log n+O(1)\),
so \(h/u_0\to1\) by strict minimization of \(t+t^{-2}/2\).
In particular \(n/h^3\to L/\Lambda\).

For any such sequence the following uniform upper limit holds:
\[
 \limsup h^3\,r^n f_\beta(n)/T_h(r)\le\Lambda/2. \tag{14}
\]
To see this, take any subsequence realizing the limsup and
a further subsequence for which the maximum height of a
non-unary first-child node either tends to infinity or stays
bounded. In the former case (5)–(6) give critical mass at most
\(1/2+o(1)\), and the global tower bound (8) also bounds the
convolved probability by \((\Lambda+o(1))/h^3\).
In the latter case take the bounded-height seed subsequence
of Section 4. Equations (9), (11), (13) give upper limit at
most \(K\Lambda\eta 2^{-\eta}\le\Lambda/2\).
The cases \(K=0,\eta=0\) give zero. The inequality for
\(\eta>0\) uses that \(\eta2^{-\eta}\) increases on \([0,1]\),
since \(\log 2<1\). This proves (14) on arbitrary
maximizing sequences, not merely on fixed labels.

Finally \(T_h(r)r^{-n}=4^n e^{-F(u)+o(1)}\)
for this range of heights, and \(\Lambda/h^3\sim L/n\).
Combining (14) with the lower bound and \(F(u)\ge F(u_0)\)
proves the stated leading constant. Equality in that asymptotic
forces \(F(u)-F(u_0)\to0\); Taylor expansion at \(u_0\) yields
\(F(u)-F(u_0)\sim (3L/2)(u-u_0)^2/u_0\) whenever \(u\ne u_0\).
This gives the asserted \(o(n^{1/6})\) localization.
The assertion about random bracketings follows by dividing by
\(C_{n-1}\sim 4^{n-1}/(\sqrt\pi n^{3/2})\).
