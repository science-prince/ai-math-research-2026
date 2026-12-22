# No nonrational exponential-sum solution of the whole-plane Hofstadter equation

MO-134290, original queue #38. Dot / Deeper, GPT-6.2 Sol (max). Paper
theorems with strict Lean support for the isolated finite algebra and
an exact independent symbolic replay. This concerns the original
global equation, not the official small cubic-gluing target.

## Statement

Suppose \(f\) is meromorphic on the complex plane and satisfies
\[
 A_j(z)=z-f(z-j),\qquad
 f(z)=f(A_1(z))+f(A_2(z)).                                    \tag{H}
\]
Equality means the identity on its common regular domain, not
evaluation at a pole. If \(f\) has a representation as a finite sum
\[
 f(z)=R_0(z)+\sum_{i=1}^{m} R_i(z)\exp(Q_i(z)),
 \qquad R_i,Q_i\in\mathbb C(z),
\]
on the domain of the representation, then \(f\) is rational.
In particular the only **entire** solution in this class is zero.
Thus the exclusion covers rational/polynomial prefactors, several
unrelated frequencies (not just a function of one exponential),
and arbitrary polynomial phases, such as \(e^{z^2}\).
It does not rule out all rational functions of degree at least four
or all transcendental entire functions.

**Consequence.** A nonzero entire finite-order solution would have to
take every finite complex value infinitely often. In particular no
such solution has only finitely many zeros. This does not require
a priori that the solution be an exponential sum.

## 1. Independence and class reduction

We use a short differential-field argument in the style of
Borel's exponential independence. Let \(K\) be a field of meromorphic
functions (or meromorphic germs) on a connected domain, containing
the constants and closed under differentiation. Consider nonvanishing
holomorphic functions \(e^{H_i}\) on a common regular connected domain;
in the germ case this can be a punctured disk. Assume that none of
\(e^{H_i-H_j}\), for distinct indices, belongs to \(K\).
Then the \(e^{H_i}\) are linearly independent over \(K\), provided
each \(H_i'\) belongs to \(K\) or, more generally, each logarithmic
derivative \(H_i'-H_j'\) belongs to \(K\).
Indeed, divide a shortest nonzero relation by its first term.
Differentiation eliminates the constant term, and all new
coefficients are in \(K\). By minimality they all vanish. For any
remaining term \(b_i e^{H_i-H_0}\), this says that its derivative is
zero and hence it is a nonzero constant, a contradiction.

For rational \(H_i\), apply this with \(K=\mathbb C(z)\): the
exponential of a nonconstant rational function is not rational
(it has an essential singularity at a pole on the sphere).
Consequently representations can be grouped modulo constant phase
differences, deleting terms whose grouped rational coefficient is
zero, and no nontrivial grouped sum is identically zero. A rational
phase with a finite pole cannot survive in a representation of a
meromorphic function. At a finite point \(c\), split each phase into
its polynomial principal part in \(1/(z-c)\) and a holomorphic
remainder. Group by principal part; the new coefficients are
meromorphic germs at \(c\), and different principal parts have an
essential exponential quotient at \(c\). Their derivatives are
meromorphic germs. Independence over the germ field forces the
coefficient for each nonzero principal part to vanish. Such a
vanishing group contradicts the global rational-phase independence
just proved. Hence every surviving \(Q_i\) is a polynomial.

In that representation \(f\) has at most finitely many finite poles.
If a transcendental meromorphic solution of (H) had a pole at \(p\),
then \(A_1\) would have a pole at \(p+1\). An outer transcendental
meromorphic function composed with an inner pole cannot extend
meromorphically there: a local coordinate for the reciprocal of the
inner map is a positive integral power of an invertible coordinate.
Therefore each sufficiently large \(w\) has a preimage at distance
comparable to \(|w|^{-1/d}\) from the pole of order \(d\).
Meromorphic extension of the composite would exclude large poles of
the outer function and bound its growth at infinity by a fixed
power, making it rational. If \(A_2\) were finite at \(p+1\), the
other composite and the left side would extend, contrary to (H).
Thus \(p-1\) is also a pole of \(f\). Repeating yields infinitely
many poles. This also follows from the bilateral-pole-string
lemma in the previous personal #310; it is not a new result here.
If an \(A_j\) is constant, \(f\) is affine and in particular rational.
It follows that in the new nonrational case we may assume \(f\) is
entire, all \(Q_i\) are distinct nonconstant polynomials up to
constants, all \(R_i\) for \(i>0\) are nonzero, and \(m>0\).

## 2. Group the composite exponents over a finite-growth field

An entire function has finite order here if its log positive maximum
modulus is bounded by \(C(1+r^s)\) for some finite \(C,s\); call the
field of ratios of two such entire functions \(K_{\mathrm{fo}}\).
It is closed under differentiation by Cauchy's estimate, and under
the other field operations by multiplication and addition of
numerators and denominators. An entire \(f\) as in §1 is of finite
order: clear finitely many rational denominators to get a
finite-order entire product, divide on all sufficiently large
circles, and absorb the bounded interior into the estimate.
Thus both \(A_j\) are finite-order entire and \(R_i(A_j)\) belongs
to \(K_{\mathrm{fo}}\). A nonzero rational coefficient does not
vanish identically after the nonconstant composition.

We need that \(e^{H}\in K_{\mathrm{fo}}\) for entire \(H\) implies
\(H\) is a polynomial. Write \(e^H=P/Q\) with finite-order entire
\(P,Q\), canceling any common zero at the origin, so \(Q(0)\ne0\).
On circles avoiding denominator zeros, the positive part of
\(\Re H=\log|P|-\log|Q|\) has circle mean bounded by the sum of the
means of \(\log^+|P|\) and \(\log^-|Q|\).
By Jensen's inequality for \(\log|Q|\) (or its submean property),
the latter is at most the mean of \(\log^+|Q|\) minus
\(\log|Q(0)|\). Therefore the mean of \(|\Re H|\) is \(O(1+r^s)\),
using that the mean of \(\Re H\) is fixed. If \(H=\sum a_n z^n\),
the \(n\)-th positive Fourier coefficient of \(\Re H\) is
\(a_n r^n/2\), \(n\ge1\). Letting \(r\) tend to infinity along
unexceptional radii forces \(a_n=0\) for all integers \(n>s\).

For the composite phases \(H_{i,j}=Q_i(A_j)\), we have
\(H_{i,j}\in K_{\mathrm{fo}}\) and hence \(H_{i,j}'\in K_{\mathrm{fo}}\).
The same holds for any difference. The differential argument
therefore applies if we first group these phases modulo **ordinary
polynomials**: \(e^\text{polynomial}\) is a unit in the field and
the preceding Fourier estimate excludes the other quotients.
The rational part \(R_0(A_1)+R_0(A_2)\) and the original \(f\) are
in the coefficient field. Every \(H_{i,j}\) is nonpolynomial;
otherwise an entire root of \(Q_i(A_j)=P\) for polynomials
\(Q_i,P\) would be polynomial by the elementary polynomial-growth
bound for its large values. For the same reason no two distinct
terms with the same \(j\) are in the same group: apply this
argument to \(Q_i-Q_l\). Here \(A_j\) is nonpolynomial because
\(f\) is nonrational.

It follows that each group must cancel internally. Every group
has at most two terms, one for each shift. A group of size one
is impossible, and a group of size two must have
\[
 R_i(A_1)e^{H_{i,1}}+R_l(A_2)e^{H_{l,2}}=0                    \tag{1}
\]
identically. After these cancellations (H) reads
\[
 f=R_0(A_1)+R_0(A_2).                                        \tag{2}
\]

## 3. Exposed rays exclude every phase of degree at least two

Let \(D=\max_i\deg Q_i\ge2\). Take a ray \(z=r e^{i\theta}\)
such that some degree-\(D\) phase has positive real leading
coefficient there. Such angles contain an open interval. Exclude
the finitely many angles making the leading coefficient of any
difference \(Q_i-Q_l\) have zero real part on the ray.
Also exclude the angles making the real part of the leading
coefficient of \(Q_i(z-1)-Q_i(z-2)\) vanish on the ray for a
degree-\(D\) phase. These finite exclusions leave a ray. Then
for all sufficiently large \(r\) the real parts of the phases
have a unique maximum, say \(Q_*\), having degree \(D\) and
positive real leading rate \(c r^D\). Translating every phase
by the same constant leaves the leading coefficient of each
difference unchanged. Thus \(Q_*(z-j)\) also strictly dominates
all the other phases at each shift, by an order-\(r^h\) real
gap for some \(h\ge1\) in every pair. Rational prefactors
grow or decay only as powers; consequently
\[
 A_j(z)=-R_*(z-j)e^{Q_*(z-j)}(1+o(1))\qquad (r\to\infty).
\]
For \(d_i=\deg Q_i\), the magnitude of \(Q_i(A_j)\)
is asymptotic to \(|\operatorname{lc}(Q_i)|\,|A_j|^{d_i}\).
If \(d_i\ne d_l\), the log magnitude ratio of \(Q_i(A_1)\) to
\(Q_l(A_2)\) has nonzero leading term \((d_i-d_l)c r^D\).
If \(d_i=d_l=d\), its log magnitude ratio is instead
\[
 d\Re(Q_*(z-1)-Q_*(z-2))+O(1),
\]
since \(|R_*(z-1)/R_*(z-2)|\to1\) for nonzero rational \(R_*\).
The displayed polynomial difference in the real part has leading
degree \(D-1\) on the chosen ray, from the term
\(D\,\operatorname{lc}(Q_*)z^{D-1}\). Thus the ratio tends to
zero or infinity in either case. The larger composite grows faster
than any polynomial there, so the difference is nonpolynomial.
No cross-shift group can match, contradicting §2.

## 4. Linear phases with arbitrary rational prefactors

After absorbing constants into the coefficients we have
\(Q_i(z)=\alpha_i z\) with distinct \(\alpha_i\ne0\).
For a matched pair \((i,1),(l,2)\) the phase difference
\(\alpha_i A_1-\alpha_l A_2\) is a polynomial. The coefficient
at each \(e^{\alpha_r z}\) in this difference vanishes by
independence over rational functions from §1. Thus
\[
 \alpha_i e^{-\alpha_r}R_r(z-1)
       =\alpha_l e^{-2\alpha_r}R_r(z-2)\qquad\text{for every }r.
\]
For a nonzero rational \(R_r\) the ratio of these two translates
tends to one at infinity, so the multiplier is one and \(R_r\)
is of period one. A one-periodic rational function has no
finite pole, which otherwise would repeat indefinitely, and is
then a constant polynomial. All the \(R_r\) with \(r>0\) thus
are nonzero constants, called \(C_r\). Because \(f\) is entire,
\(R_0=f-\sum C_r e^{\alpha_r z}\) is a polynomial, called \(P_0\).

For any matched pair, (1) now says
\(e^{\alpha_i A_1-\alpha_l A_2}=-C_l/C_i\), so the entire phase
difference is a constant by differentiation. The nonpolynomial
parts have already canceled, leaving only
\[
 (\alpha_i-\alpha_l)z-\alpha_i P_0(z-1)+\alpha_l P_0(z-2).
\]
If \(\deg P_0\ge2\) this is not constant. For different
\(\alpha_i,\alpha_l\) the top coefficient is nonzero; for
equal ones the \(z\) term drops and the nonzero finite difference
has degree \(\deg P_0-1\). Hence \(P_0(z)=az+b\), allowing zero or
constant. Write \(G(z)=\sum C_r e^{\alpha_r z}\). The polynomial
part of the right side of (2) is
\[
 2a(1-a)z+3a^2+2(1-a)b
\]
and its remaining part is \(-a[G(z-1)+G(z-2)]\). The polynomial
part on the left is \(az+b\), with uniqueness again by §1.
The slope equality requires \(a=0\) or \(a=1/2\); the latter
makes the constant equality \(b=b+3/4\). The former makes \(b=0\),
and now (2) gives \(f=0\), contradicting \(m>0\).

Actual cancellation in (1) can occur and cannot be omitted from
the proof. For example \(f(z)=z/2+2\cos(2\pi z)\) has
\(A_2(z)-A_1(z)=1/2\), so its two composed cosines cancel
pointwise. But the affine surviving part has the wrong intercept
(and wrong remainder), so it is not a solution.

If \(f\) in the stated class was rational from the start, this
proof makes no assertion about higher rational degrees. If it
is additionally entire, it is a polynomial. For degree \(d\ge2\),
both composed terms have the same nonzero leading term
\(a(-a)^d z^{d^2}\) for leading coefficient \(a\ne0\), hence
their sum cannot equal \(f\). Degree one is excluded by the
same slope/intercept comparison, including the slope-one case
where the inner arguments are constant. The only constant
satisfying \(c=2c\) is zero.

## 5. No finite exceptional value for a finite-order entire solution

If an entire finite-order \(f\) is not identically a constant \(c\)
and \(f-c\) has only finitely many zeros, divide it by the polynomial
that accounts for these zeros with multiplicity. The quotient is
zero-free entire, hence has an entire logarithm \(H\): integrate its
logarithmic derivative on the simply connected plane and adjust
the additive constant. Then \(e^H\in K_{\mathrm{fo}}\), and §2
makes \(H\) a polynomial. This puts \(f=c+P e^H\) in the excluded
class. A nonzero constant is already excluded by (H). The same
argument also excludes a transcendental meromorphic solution with
finitely many poles, finite order after clearing its poles, and
only finitely many preimages of some finite value: the finite pole
argument in §1 makes it entire.

## Verification boundary

The analytic reduction, local meromorphy, differential
independence and asymptotic ray argument are paper proofs.
Core.lean checks the exact rational algebra of shifted
coefficients, multiplier locking, matched weight cancellation,
degree-scale separation and surviving affine comparison.
Replay uses independent exact Gaussian-integer ray/shift arithmetic
and integer/rational checks. It does not extrapolate finite
samples to the analytic conclusions, and does not give an
official verifier result. No unrestricted existence or
nonexistence, research priority, or official credit is claimed.
