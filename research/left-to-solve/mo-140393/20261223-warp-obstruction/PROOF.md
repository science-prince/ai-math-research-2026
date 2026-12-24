# Sharp weighted jet obstructions for asymptotic Killing fields on a warped cylinder

Original queue #60, [MO 140393](https://mathoverflow.net/questions/140393), Deeper / Dot + GPT-6.2 Sol (max). This is a distinct paper theorem about two independently deformed radial factors. The registered recurrence, the derivative convention, and the classical quadratic AdS lift are prior; see SOURCES.md. No official solution or priority claim is made.

## Setting and results

On an exterior with coordinates $t\in\mathbb R$, $r\gg1$, and $\phi\in\mathbb R/(2\pi\mathbb Z)$, consider
$$
g=-F(r)\,dt^2+H(r)^{-1}\,dr^2+r^2d\phi^2,\qquad
F=r^2+c_F+O(r^{-1}),\quad H=r^2+c_H+O(r^{-1}).
$$
Use formal Laurent series in $1/r$ with finite upper cutoff and smooth, periodic tangential coefficients. In a formal series, $O(r^a)$ means all coefficients above power $a$ vanish. Alternatively, require $F/r^2,H/r^2$ to be real analytic at $1/r=0$ and work with Laurent-analytic-in-$r$, smooth-in-$(t,\phi)$ fields. The original metric is the special quadratic case $F=H=r^2+1$ after rescaling length units.

For $K=\mathcal L_Xg$, call $q\ge0$ the required level if
$$
K_{tt},K_{t\phi},K_{\phi\phi}=O(r^{-q}),\qquad
K_{rt},K_{r\phi}=O(r^{-q-1}),\qquad K_{rr}=O(r^{-q-4}).
\tag{1}
$$
The following statements classify boundary data, not all vanishing-boundary subleading fields.

1. At level zero all smooth periodic chiral pairs $f_\pm(t\pm\phi)$ are realized. At level one unequal constants $c_F,c_H$ allow only the two translations. For equal constants $c_F=c_H=c$, the chiral data obey $f_\pm'''+c f_\pm'=0$. Beyond translations there are four real harmonic directions precisely when $c=n^2$ for a positive integer $n$.
2. In the equal-constant case let the first nonzero inverse-power pair be $(a,b)$ at order $r^{-k}$, $k\ge1$. For the exact radial representative, the first nonzero possible tangential residual is its order-$r^{-k}$ jet
   $$
   \big(((k+2)a-b)s,\ -aV,\ bs\big)
   \tag{2}
   $$
   in the row order $tt,t\phi,\phi\phi$. Here $s=-f_+'-f_-'$, $V=f_+'-f_-'$. Hence the harmonic data satisfy levels $1,\ldots,k$ but only translations satisfy level $k+1$ or above. A combination of all six residual jets below makes the obstruction independent of permissible leading gauge corrections. If there is no inverse-power tail, the harmonic representatives have $K=0$ identically in the formal or analytic setting.
3. In the smooth setting with just $F=r^2+c_F+o(1)$, $H=r^2+c_H+o(1)$, $F'=2r+o(r^{-1})$ and $F,H>0$ on the exterior, an exact, periodic Killing field other than a translation is possible only when $F=H=r^2+n^2$ there. Conversely those quadratics admit the four harmonic directions. Thus $F=r^2+1+e^{-r}$, $H=r^2+1$ has all six asymptotic directions to every power order, but only the two translations are exact.

## Radial normal form and boundary data

Writing $X=T\partial_t+R\partial_r+P\partial_\phi$, direct differentiation gives
$$
\begin{aligned}
K_{rr}&=2H^{-1/2}\partial_r(R/\sqrt H),\\
K_{rt}&=-F T_r+H^{-1}R_t,&K_{r\phi}&=r^2P_r+H^{-1}R_\phi,\\
K_{tt}&=-F'R-2F T_t,&K_{t\phi}&=-F T_\phi+r^2P_t,\\
K_{\phi\phi}&=2rR+2r^2P_\phi.
\end{aligned}
$$
Let $I=\int_r^\infty du/(F(u)\sqrt{H(u)})$ and $J=\int_r^\infty du/(u^2\sqrt{H(u)})$, interpreting these as termwise primitives with zero constant in the formal case. Each integrand starts at $r^{-3}$; their primitives have no logarithmic term. In the analytic case, the square root with leading term $r$, the inverse factors, and these primitives are convergent near $1/r=0$.

At any level $q$, the $rr$ bound implies $\partial_r(R/\sqrt H)=O(r^{-q-3})$. Integration gives $R=s\sqrt H+O(r^{-q-1})$. Substituting into the other two radial rows, dividing by $F$ or $r^2$ and integrating gives
$$
T=T_0-s_t I+O(r^{-q-2}),\qquad
P=P_0+s_\phi J+O(r^{-q-2}).
\tag{3}
$$
Indeed $H^{-1}(R-s\sqrt H)_t$ and its $\phi$ analogue are $O(r^{-q-3})$, subleading to the stipulated radial mixed residuals. This use of tangential differentiation preserves formal or analytic coefficient orders. Deleting the three remainders kills all three radial rows exactly and changes the tangential rows only by $O(r^{-q})$, because $F'=O(r)$, $F=O(r^2)$. Thus a solution to (1) exists for prescribed boundary data if and only if the exact radial representative works. Its integration data $s,T_0,P_0$ are uniquely determined by any solution: these are its leading radial coefficient and its two tangential limits.

The $r^2$ tangential terms require
$$
s=-T_{0,t}=-P_{0,\phi},\qquad V=T_{0,\phi}=P_{0,t}.
$$
The combinations $T_0+P_0$ and $T_0-P_0$ solve the two transport equations, so $T_0=f_+(t+\phi)+f_-(t-\phi)$, $P_0=f_+(t+\phi)-f_-(t-\phi)$. The $f_\pm$ are separately $2\pi$-periodic, since each combination is periodic in $\phi$. In particular $s_{tt}=s_{\phi\phi}$ and $s_{t\phi}=-V_{tt}$. Substituting (3) with the remainders deleted gives exactly
$$
\begin{aligned}
K_{tt}&=(2F-F'\sqrt H)s+2FI\,s_{tt},\\
K_{\phi\phi}&=(2r\sqrt H-2r^2)s+2r^2J\,s_{\phi\phi},\\
K_{t\phi}&=(r^2-F)V+(FI+r^2J)s_{t\phi}.
\end{aligned}
\tag{4}
$$
Each row is $O(1)$. At order zero the three coefficients in the order $tt,t\phi,\phi\phi$ are
$$
(2c_F-c_H)s+s_{tt},\qquad -c_F V-V_{tt},\qquad c_H s+s_{tt}.
\tag{5}
$$
Both $I,J$ start at $1/(2r^2)$. Subtracting the first and third equations gives $2(c_F-c_H)s=0$. If $s=0$, independence of $t+\phi$ and $t-\phi$ on the covering plane and periodicity imply both chiral derivatives vanish, so $V=0$. If $c_F=c_H=c$, combining the two conditions on sum and difference of the derivatives gives $f_\pm'''+cf_\pm'=0$ separately. For $y=f_\pm'$, periodic integration by parts of $y''+cy=0$ shows $y=0$ when $c<0$, and $c=0$ gives constant $y$, which periodicity of $f_\pm$ forces to be zero. For $c>0$ a nonzero $2\pi$-periodic sinusoid requires $\sqrt c$ a positive integer. There are then sine and cosine directions for each chirality, independent of the two translations.

## Quadratic cancellation and first tail

Set $F_c=r^2+c$. For $F=H=F_c$ the two integrals are
$$
I_c=(1-r/\sqrt{F_c})/c,\qquad J_c=(\sqrt{F_c}/r-1)/c
$$
when $c\ne0$, and both are $1/(2r^2)$ for $c=0$. These expressions follow by differentiation and their zero limits at infinity. Direct multiplication gives
$$
2F_c-F_c'\sqrt{F_c}=2cF_c I_c,\quad
2r\sqrt{F_c}-2r^2=2cr^2J_c,\quad
F_c I_c+r^2J_c=1 .
$$
On the selected modes $s_{tt}=s_{\phi\phi}=-cs$ and $s_{t\phi}=cV$. The three identities kill (4) completely.

Now let $F-F_c=a r^{-k}+O(r^{-k-1})$, $H-F_c=b r^{-k}+O(r^{-k-1})$ with $(a,b)\ne(0,0)$. The square-root difference starts with $(b/2)r^{-k-1}$; hence
$$
F'\sqrt H-F_c'\sqrt{F_c}=(b-ka)r^{-k}+O(r^{-k-1}).
$$
In calculating $I-I_c,J-J_c$, their integrand differences are $O(r^{-k-5})$ and primitives $O(r^{-k-4})$, so $FI-F_cI_c,r^2(J-J_c)=O(r^{-k-2})$. Thus the integral terms in (4) cannot change the first nonquadratic jet. The remaining terms give exactly (2). If $b\ne0$, the third row detects $s$; for $b=0$ the first row detects $s$ since $a\ne0$ and $k+2\ne0$. Every nonzero harmonic boundary pair has $s\not\equiv0$ (as shown above). The first nonzero tangential jet cannot be removed while preserving the radial bounds at level $k+1$, by the normal form.

## Explicit invariant at finite level

For $q\ge1$, write $j=q+2$. Let $E=[r^{-q-4}]K_{rr}$, $U=[r^{-q-1}]K_{rt}$, $W=[r^{-q-1}]K_{r\phi}$, and $M_{\mu\nu}=[r^{-q}]K_{\mu\nu}$ for tangential indices $\mu,\nu$. The differences of any field of level $q$ from its exact radial representative have leading possible terms
$$
R:\ \alpha r^{-q-1},\qquad
T:\ \tau r^{-q-2},\qquad
P:\ \pi r^{-q-2}.
$$
In the radial rows these induce $E=-2j\alpha,\ U=j\tau,\ W=-j\pi$; their induced tangential jets are
$$
(-2\alpha-2\tau_t,\ -\tau_\phi+\pi_t,\ 2\alpha+2\pi_\phi).
$$
Consequently
$$
\left(M_{tt}-\frac{E-2U_t}{j},\
M_{t\phi}+\frac{U_\phi+W_t}{j},\
M_{\phi\phi}+\frac{E+2W_\phi}{j}\right)
\tag{6}
$$
is independent of the leading correction and equals the corresponding exact radial jet. This extracts (2) at $q=k$ from all six rows without assuming a field is already in radial gauge. At the next level all six counted coefficients would be zero, inconsistent with that nonzero invariant.

## Exact rigidity without analytic assumptions

For the stated smooth class the same integrals are real functions and solve the radial equations exactly for any Killing field. Since those equations were integrated without a series, their integration data are exhaustive. Dividing by $r^2$ and taking the limit yields the same chiral boundary equations. Taking the order-zero limit then gives (5): use $\sqrt H=r+c_H/(2r)+o(r^{-1})$, $F'=2r+o(r^{-1})$, and $r^2I,r^2J\to1/2$. Nontranslation boundary data require $c_F=c_H=c=n^2$; both $s$ and $V$ are nonidentically zero (the same independence and periodicity argument works for either sum or difference of chiral derivatives). With exact $K_{\phi\phi}=0$ and $s_{\phi\phi}=-cs$, the scalar $w=\sqrt H/r$ satisfies $w=1+cJ$ at every exterior radius. Differentiation gives $(w^2)'=-2c/r^3$; $w\to1$ yields $H=r^2+c$.

Now $K_{t\phi}=0$ and $s_{t\phi}=cV$ give
$$
F(1-cI)=r^2+c r^2J_c=r\sqrt{r^2+c}.
$$
Let $p=1-cI$; it is positive by the preceding equality and $F>0$. Its logarithmic derivative is $p'/p=c/[r(r^2+c)]$. The function $r/\sqrt{r^2+c}$ satisfies the same equation and tends to 1, as does $p$; therefore they agree. Substitution gives $F=r^2+c$. Conversely the quadratic identities prove exact realization. The exponential deformation of the $c=1$ example has all derivatives smaller than any inverse power; its contribution to the weighted residuals of the exact radial representatives is also smaller than any inverse power by (4) and the integrals. It has every formal direction but violates the necessary equality for an extra exact Killing field.

## Verification scope

Core.lean verifies the finite rational row manipulations, including the jet invariant, quadratic cancellation given the normalized scalar factors, and the vanishing of the radial boundary coefficient when the first-obstruction rows vanish. It does not formalize the differential-geometric calculation, formal Laurent primitives, smooth ODE argument, or analytic realization. The independently coded exact replay operates on truncated rational Laurent series and six directly differentiated rows. See VERIFICATION.md and the frozen receipts.
