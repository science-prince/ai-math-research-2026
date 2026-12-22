# Global polynomial normal forms and exact local fibers of the p-adic Euler series

**Original queue #56 (MO 104399), independent personal research stage.** We study the argument-variable family behind the fixed constants, not an identity between different values at $x=1$. Analytic, counting, and measure arguments below are paper proofs; Core.lean checks their indicated integer algebra and is not a Lean formalization of the analytic theorem. No claim of literature-wide priority or official acceptance.

Write $A_p=\mathbb Z_p\langle X\rangle$ for the ring of restricted power series, with the coefficient (Gauss) norm. Let $\lambda\in\mathbb Z_p$ and
\[
 G_\lambda(x)=\sum_{j=1}^\infty (-1)^j\prod_{i=1}^{j-1}(\lambda+i)\,x^j,\quad
 F_\lambda(x)=1+\lambda G_\lambda(x)
             =\sum_{j\ge0}(-1)^j(\lambda)_j x^j .
\]
The empty product is 1. The classical signed factorial series in MO 104399 is $F_1(x)$, evaluated at $x=1$ in the question. The normalized formulation includes $\lambda=0$ without division, and all negative integral parameters, including terminating cases.

Each full block of $p$ factors in a coefficient contains a factor in $p\mathbb Z_p$, even at arbitrary $\lambda\in\mathbb Z_p$. Thus the coefficient of $x^j$ has valuation at least $\lfloor(j-1)/p\rfloor$, and $G_\lambda\in A_p$. For integer parameters the all-moduli block bound, truncation stability, and ODE remainder are proved in Lean. Reduction modulo $p^n$ uses terms through $j=pn$; derivatives and formal Taylor coefficients also agree with these truncations because differentiation multiplies coefficients by integers. The coefficient recurrence, including the first coefficient $-1$, gives
\[
 x^2G_\lambda'(x)+(1+\lambda x)G_\lambda(x)=-x,\qquad
 x^2G_\lambda''(x)+(1+(\lambda+2)x)G_\lambda'(x)+\lambda G_\lambda(x)=-1 . \tag{1}
\]
These are identities of restricted power series. Taylor expansion and its usual derivative on $\mathbb Z_p$ can also be justified directly by the binomial formula and convergence of the coefficients. A valid characteristic-zero integer identity for the finite differentiated recurrence, in the equivalent $xG''$ scaling, is checked in Lean.

## 1. Global normal form, and what is unique

We use the following elementary digitwise lemma. Let $f\in A_p$ with $\bar f'\ne0$ as a **polynomial** in $\mathbb F_p[X]$, and put $d=\deg\bar f$, $e=\deg\bar f'$. Choose any degree-$d$ polynomial lift $P_0$ of $\bar f$. There is exactly one pair
\[
 \phi=X+pR\in A_p,\qquad
 P=P_0+pV,\quad V\in\mathbb Z_p[X],\ \deg V<e
\]
such that $f=P\circ\phi$ in $A_p$. If $e=0$, $V=0$. Here uniqueness is relative to the chosen lift, the output-coefficient constraint, and the requirement $\bar\phi=X$ in the polynomial ring, not merely as a function on $\mathbb F_p$. No uniqueness for arbitrary analytic changes of coordinates is claimed.

Start at $P_1=P_0,\ \phi_1=X$. Suppose $f-P_j(\phi_j)\in p^j A_p$, $j\ge1$, and reduce the quotient modulo $p$ to obtain a finite polynomial $E_j$. Euclidean division gives the unique
\[
 E_j=\bar f'\,U_j+V_j,\quad \deg V_j<e.
\]
Lift $U_j,V_j$ coefficientwise and set $\phi_{j+1}=\phi_j+p^j U_j$ and $P_{j+1}=P_j+p^j V_j$. The first-order polynomial Taylor expansion, modulo $p^{j+1}$, makes the correction precisely $p^j(\bar f' U_j+V_j)$: $2j\ge j+1$, and $\bar\phi_j=X$. The coefficient corrections are Cauchy in the Gauss norm. Completeness of $A_p$ follows by coefficientwise completeness and the uniform tail estimate for a Cauchy sequence. Composition is continuous here: substitution by any $\|\phi\|\le1$ is bounded and well defined by summing each power with its coefficient, and subtracting two substituted series gives norm bounded by $\|\phi-\tilde\phi\|$ for a series of norm at most 1. Thus the limits give the identity and maintain the finite degree requirement on $P$. If two normalized pairs agree modulo $p^j$, their differences divided by $p^j$ reduce to a quotient/remainder pair of the zero polynomial, so they agree modulo $p^{j+1}$. They agree modulo $p$ by hypothesis; induction proves uniqueness. This rules out even local-to-identity symmetries within the stated constraints.

On $\mathbb Z_p$, any integral restricted series is 1-Lipschitz by subtracting powers. Therefore $X+pR$ preserves distances exactly, and has an inverse by the contraction $x\mapsto y-pR(x)$. The inverse is itself restricted analytic: iterate $H\mapsto X-pR(H)$ in the closed norm unit ball of $A_p$, where the same Gauss-norm power-subtraction bound gives a contraction. Such isometries preserve normalized Haar measure because they biject, at identical depths, residue balls and their complements.

Apply the lemma to $G_\lambda$ (its linear coefficient is $-1$). If $r\in\{0,\ldots,p-1\}$ is the residue of $\lambda$, then $d=p-r$, with $d=p$ when $r=0$. For $1\le j\le d$, its coefficient modulo $p$ is $-(d-1)!/(d-j)!$; the next one is zero. In particular $\bar G_\lambda$ really is a degree-$d$ polynomial even for $d=p$, and for a unit $x$
\[
 \bar G_\lambda(x)=-(d-1)!\,x^d\sum_{h=0}^{d-1}\frac{x^{-h}}{h!}.
\]
The lemma applies even where $p\mid d$ because the derivative polynomial still contains the constant coefficient $-1$. With the same $P_0$, the pair is preserved modulo $p^n$ by changing $\lambda$ modulo $p^n$; the truncated coefficient formulas and digitwise uniqueness show this. Every fiber on $\mathbb Z_p$ is finite, of size at most $d$, since it bijects to a fiber of the nonconstant polynomial $P$.

**Special cases.** For $\lambda\equiv-1\pmod p$ choose $P_0=-X$; there is no remainder and $G_\lambda=-\phi$ is an isometric bijection. For odd $p$ and $\lambda\equiv-2\pmod p$, choose $P_0=-X-X^2$. Only the constant may change, so $G_\lambda(x)=b+1/4-(\phi(x)+1/2)^2$ on all of $\mathbb Z_p$. For $p=2$ and even $\lambda$, choose $P_0=X^2-X$: its derivative reduces to the nonzero constant $-1$, so $G_\lambda=\phi^2-\phi$ exactly. The map on each parity class is an isometry onto $2\mathbb Z_2$: for $z,w$ in the same parity class, difference is $(z-w)(z+w-1)$ with second factor odd, and the derivative is odd for every $z$. Each target in $2\mathbb Z_2$ has one root of $z^2-z-y$ in each parity class by elementary Hensel lifting; other targets have none. Hence for even $\lambda$ the globally defined involution $\phi^{-1}(1-\phi(x))$ pairs the entire fibers, with no fixed points. For odd $\lambda$, $G_\lambda=-\phi$ globally. This accounts for all binary cases, including $\lambda=0$. In particular $F_1$ is a Haar-preserving isometric bijection of $\mathbb Z_2$.

In contrast, $F_1$ is not surjective even modulo **any odd prime**: its degree-$(p-1)$ coefficient modulo $p$ is $-1$ by Wilson, so summing over $\mathbb F_p$ yields 1 mod $p$. A permutation would sum to 0. This observation does not say how many first digits are missed.

## 2. Exact branch and fiber classifications for odd $p$

Let $a$ run over residue classes. If $\bar G_\lambda'(a)\ne0$, the entire disk $a+p\mathbb Z_p$ is sent isometrically onto $G_\lambda(a)+p\mathbb Z_p$. Indeed the first-order Taylor remainder of an integral restricted series is divisible by the square of the increment; the divided difference for points of the same residue class therefore has the nonzero derivative as its residue. The inverse is obtained by lifting each prescribed compatible target digit uniquely, at every precision. This also applies to the derivative map when its derivative is a unit on the source disk.

In a critical residue class, the first identity (1) shows $a\ne0$ and $1+\bar\lambda a\ne0$: $G'_\lambda(0)=-1$, and $1+\bar\lambda a=0$ would force $a=0$. The two identities give $\bar G_\lambda''(a)=-[a^2(1+\bar\lambda a)]^{-1}\ne0$. Thus $G_\lambda'$ has a unique zero $c$ in that entire disk by digit lifting. At this zero put
\[
 \beta=G_\lambda(c)=\frac{-c}{1+\lambda c},\qquad
 q_c=\frac{G_\lambda''(c)}2=-\frac{1}{2c^2(1+\lambda c)}.
\]
The first digits of different critical values are distinct: this follows from injectivity of $a\mapsto-a/(1+\bar\lambda a)$ away from its pole. The algebraic nondegeneracy and separation identities modulo arbitrary integer moduli are checked in Lean.

For $h\in p\mathbb Z_p$, write $G_\lambda(c+h)=\beta+q_c h^2 B(h)$ with $B(0)=1$, $B\in A_p$, by the binomial Taylor series (shift by $c$ preserves the ring and the coefficients are integral). Now $B(pZ)\in1+p A_p$. It has a unique square root $1+W(Z)$ with $W\in pA_p$: the equation for $W$ is the contraction $W\mapsto(B(pZ)-1-W^2)/2$ on $p A_p$, since $p$ is odd. Consequently
\[
 G_\lambda(c+h)=\beta+q_c\psi_c(h)^2,\qquad
 \psi_c(pz)=p z(1+W(z)).
\]
The coordinate is an isometry of $p\mathbb Z_p$ onto itself, as the scaled coordinate $z(1+W(z))$ is of the form $z+pR(z)$. Thus the entire disk, not just an unspecified small neighborhood, has the exact square normal form. Odd-$p$ quadratic Morse coordinates are classical; the point here is that (1) ensures every critical class has this form, determines the unit $q_c$, and prevents any overlap of the critical output residue classes.

A regular disk contributes exactly one preimage for each target in its output residue class. A critical disk contributes exactly one for $y=\beta$, exactly two for $(y-\beta)/q_c$ a nonzero square in $p^2\mathbb Z_p$, and zero otherwise. For one branch the exact number of preimages of a target residue $y\bmod p^n$ (source also counted mod $p^n$, $n\ge1$) is:
- $p^{\lfloor n/2\rfloor}$ if $y\equiv\beta\bmod p^n$;
- $2p^k$ if $v_p(y-\beta)=2k<n$, $k\ge1$, and $(y-\beta)/(q_cp^{2k})$ is a unit square modulo $p$;
- zero otherwise.

The first statement counts the multiples of $p^{\lceil n/2\rceil}$. The second comes from the two unit roots mod $p^{n-2k}$, each giving $p^k$ distinct source lifts. For $n=1$ the only nonzero case counts the critical source disk once, and for $n=2$ all residues of that disk map to one target. No even-prime version of the odd-prime square argument is used.

Let $m_b$ be the number of *regular* classes mapping to the target digit $b$, $R=\#\{b:m_b>0\}$, $C$ be the number of critical classes, and $C_0$ the number of critical classes with $m_{\bar\beta}=0$. The exact image cardinality mod $p^n$ is
\[
 R p^{n-1}+ C_0\!\left(1+\frac{p-1}{2}
              \sum_{k=1}^{\lfloor(n-1)/2\rfloor}p^{n-2k-1}\right).
\]
Indeed a regular image occupies the whole target class; a critical-only image contributes its zero offset plus the displayed counts on even valuation shells. The Haar measure of the image in $\mathbb Z_p$ is $R/p+C_0/[2p(p+1)]$; one critical image has shell measure $(p-1)p^{-2k}/(2p)$ at valuation $2k$ and no other shells. These numbers may be read from the first-digit table plus the shape lemma; higher digits are needed for the actual positions of the critical images.

## 3. Exact Haar law and collision growth

Use normalized Haar on $\mathbb Z_p$ for the argument $X$. The image law of $G_\lambda(X)$ has no atoms and has density almost everywhere
\[
 D(y)=m_{\bar y}+\sum_{c\ \mathrm{critical}}\sum_{k\ge1}
  2p^k\,{\bf1}_{\beta_c+q_c p^{2k}(\mathbb Z_p^\times)^2}(y).
\]
The factor $2p^k$ follows either from the preceding exact congruence count or two inverse branches on each fixed unit-square residue disk and the scale change. Singletons $\beta_c$ have zero probability since their fibers are finite. Each critical summand is supported in a slightly smaller subset of its own residue class; hence there are no overlapping critical summands. The geometric shell integrals show that if $C>0$, $D$ belongs to $L^s$ exactly for $1\le s<2$ among such exponents; it is in weak $L^2$, and its tail is comparable to $t^{-2}$ as $t\to\infty$. If $C=0$ it is bounded and locally constant. For $p=2$ it is identically 1 for odd $\lambda$, or equals $2{\bf1}_{2\mathbb Z_2}$ for even $\lambda$.

For independent Haar $X,Y$ and $n\ge2$, the exact ordered collision probability at odd $p$ is
\[
 {\Pr}\{G_\lambda(X)\equiv G_\lambda(Y)\bmod p^n\} =
 p^{-n-1}\left(\sum_b m_b^2+2\sum_c m_{\bar\beta_c}\right)
 +C p^{-n}\left[1+(n-2)(1-p^{-1})\right].                  \tag{2}
\]
At $n=1$ use $p^{-2}\sum_b(m_b+{\bf1}_{b\text{ critical output}})^2$. To prove (2), the regular mass at any target ball is $m_b p^{-n}$, and each critical disk supplies mass $p^{-1}$ to its output class; this accounts for the square and twice-cross terms. No two critical disks can collide. Conditional on both arguments in the same critical disk, use the isometric coordinate and divide by $p$; then $p^{n-2}$ must divide $U^2-V^2$, with $U,V$ independent Haar. At odd $p$ the sum-and-difference linear change is invertible over $\mathbb Z_p$, so the two valuations of $U-V,U+V$ are independent geometric with tail $p^{-t}$. The probability their sum is at least $M=n-2$ is $p^{-M}\{1+M(1-1/p)\}$, by splitting on whether the first is at least $M$ or equals an integer in $[0,M-1]$. Multiply by the two disk masses $p^{-2}$. Thus **one critical disk already changes the collision scale from constant times $p^{-n}$ to linear-in-$n$ times $p^{-n}$**. The deterministic memoryless digit law here is not a heuristic about prime values or event independence across precisions.

## 4. Fixed constants and limits of the conclusion

For the original $F_1$ the residue 0 on any odd-$p$ first digit can never arise from a critical class, since $F_1(c)=1/(1+c)$ there. Thus every root class of $\overline{F_1}$ lifts uniquely to a simple zero on $\mathbb Z_p$, and throughout that disk the valuation of $F_1$ is exactly the valuation of distance from the zero. At a critical disk meeting $x=1$ instead, one has $1-2s_p=F_1'(1)$ with $s_p=F_1(1)$, so the isometry of $F_1'$ on that disk and the square normal form give
\[
 v_p(s_p-F_1(c))=2v_p(1-c)=2v_p(1-2s_p),
\]
including an infinite valuation if $c=1$. This is a local relation, not a relation among fixed values at different primes. The finite check through primes 251 finds criticality mod $p$ at $x=1$ exactly for $p=3,7,17$; no infinitude or density is inferred.

For the illustrative product, the **original MathOverflow notation uses exponents** $1-p^{-3}$, not multiplicative factors. Integrality gives $|s_p|_p\le1$, and the exact residues $s_2\equiv4\bmod8$ and $s_5\equiv20\bmod25$ give an upper bound $2^{-7/4}5^{-124/125}<1$ for that nonnegative product (defined as the decreasing limit of finite products; a zero factor is harmless). This is only a clarification with elementary certificates; the earlier thread already explains why the suggested identity fails, and these facts are not presented as the new result. We do not settle irrationality, nonvanishing at every prime, or any substantive general identity involving the fixed real and $p$-adic values. Prior personal #177 and #336 concern Padé/adelic approximation, not the argument-variable structure above.
