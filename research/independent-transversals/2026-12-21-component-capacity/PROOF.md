# Component-sensitive lower bound for independent transversals

**Scope.** Value 2 #3, independent-transversals-count-at-twice-maximum-degree. A restricted case and profile criterion, not the full registered statement. The general argument below is a mathematical proof on paper; the shipped Lean file checks only the exact finite fixtures and scalar integer inequalities. This is not an official OMA solution.

## Profile bound

Let $n,d\ge1$ be integers. Partition a finite graph of maximum degree at most $d$ into $n$ parts of size $2d$. Delete intrapart edges, which cannot interfere with transversals, and index the connected components by $j$. Define $A_{ij}=|P_i\cap C_j|/(2d)$, $s_j=\sum_i A_{ij}$, and $D_j=|\{i:A_{ij}>0\}|$. When every $s_j\le1$, the number $N$ of independent transversals satisfies
$$
N\ \ge\ (2d)^n\prod_j r_{D_j}(s_j),\qquad
r_D(s)=\frac{(1-s/D)^{D-s}}{(1-s)^{1-s}}.
$$
At endpoints set $r_D(0)=1$, $r_1(1)=1$, and $r_D(1)=(1-1/D)^{D-1}$ for $D>1$.

In fact we count only choices hitting distinct components. In $p(x)=\prod_i\sum_j A_{ij}x_j$, their normalized number is the sum of the squarefree coefficients. This polynomial has nonnegative coefficients and is real stable (nonzero whenever all variables have strictly positive imaginary parts) by inspection of each linear factor. For a vector $s$, let $\operatorname{cap}_s(f)=\inf_{x>0} f(x)/\prod x_j^{s_j}$. Weighted AM–GM row by row gives $\operatorname{cap}_s(p)=1$, as witnessed by the all-ones vector.

Apply $T_j f=[(1+\partial_j)f]_{x_j=0}$ to each variable. It preserves nonnegative coefficients and does not increase the remaining degrees. It preserves stability up to the zero polynomial: with other variables fixed in the upper half-plane, any roots of the univariate section are in the closed lower half-plane. If the section is nonconstant, the imaginary part of its logarithmic derivative at each upper-half-plane point is strictly negative by the sum-of-reciprocals formula, so it cannot equal $-1$. A nonzero constant section is unchanged. Specialization at zero preserves stability up to zero by Hurwitz.

To bound capacity loss, fix the remaining $y>0$; the univariate section $g(t)$ then has nonnegative coefficients and only nonpositive real roots (specialize by Hurwitz and use real coefficients). Its positive $s$-capacity is at least $\operatorname{cap}_{\mathbf s}(f)\prod_{k\ne j}y_k^{s_k}$ if the latter capacity is positive. At $s=0$, $\inf_{t>0}g(t)=g(0)\le g(0)+g'(0)$. At $0<s<1$ positive capacity forces $g(0)>0$ and $g$ nonconstant. Then $g(t)=C\prod_{i=1}^D(1+b_it)$, padding with $b_i=0$, where $C=g(0)>0$, $b_i\ge0$, and $B=\sum b_i>0$. Hence by AM–GM $g(t)\le C(1+Bt/D)^D$. Evaluate at $t=s/[B(1-s/D)]$ to get
$$
\operatorname{cap}_s(g)\le C(B/s)^s(1-s/D)^{s-D}.
$$
A second weighted AM–GM gives $1+B\ge (1-s)^{s-1}(B/s)^s$, establishing $g(0)+g'(0)\ge r_D(s)\operatorname{cap}_s(g)$. At $s=1$, if $g(0)=0$, the capacity is $g'(0)$ by coefficient monotonicity. For $g(0)>0,D=1$, the capacity is likewise $g'(0)$ by taking $t\to\infty$. Otherwise the same evaluation works at $s=1,D>1$, replacing weighted AM–GM by $1+B\ge B$. Taking the remaining infimum proves the loss factor; it is positive, so induction applies and the final constant is the squarefree coefficient sum.

## Uniform thresholds

When all $s_j\le\rho<1$, use the preceding bound with the common degree cap $D=n$. On $[0,\rho]$, $\log r_n$ is concave since its second derivative is $1/(n-s)-1/(1-s)\le0$. Its chord from zero, together with $\sum_j s_j=n$, yields $N/d^n\ge 2^n r_n(\rho)^{n/\rho}$. Using $(1-u)\log(1-u)\ge -u+u^2/2$ (twice integrating $1/(1-u)\ge1$) gives
$$
\log (N/d^n)\ge n\left(\log2-1-\frac{1-\rho}{\rho}\log(1-\rho)\right)+\frac{\rho}{2}.
$$

* If $\rho=4/5$, the coefficient of $n$ is greater than $0.09$ using $\log 2>0.69,\log 5>1.6$. For $n\ge4$ the bound exceeds $0.7>\log2$. At $n=3$ use the exact chord inequality $15^{33}<2^8 5^3 11^{33}$. At $n=2$ there are $4d^2$ candidate pairs and at most $2d^2$ cross edges by the degree bound. At $n=1$ there are $2d$ choices. Thus components of at most $8d/5$ vertices suffice for $N\ge2d^n$.
* If $\rho=5/6$, $\log2>0.693$ and $\log3>1.097$ give a coefficient greater than $0.051$. For $n\ge6$ this yields $0.051n+5/12>0.7>\log2$. At $n=5$ use $6^{25}<96\cdot5^{25}$. Thus for $n\ge5$ the maximum component size can be raised to $5d/3$.
* Log comparisons follow from $\log((1+t)/(1-t))=2\sum_{k\ge0}t^{2k+1}/(2k+1)$: use three terms at $t=1/3$, four at $1/2$ and $2/3$, and for the upper bound $\log2\le 2/3+(2/3)(1/3)^3/(1-1/9)=25/36$.

## Fixtures and relation to prior work

Construct a disjoint union of complete multipartite components, with repeated appearances of a part in a component denoting distinct vertices from the same part. Both six-part $d=2$ fixtures have degree two everywhere, nonbipartite conflict graph, and complete part quotient. Eight triangles give 452 transversals; three $C_4$'s and four triangles give 288. Here independent transversals are exactly the distinct-component selections. The second example lies outside $8d/5$ and $5d/3$, but its profile has three $(s,D)=(1,2)$ and four $(3/4,3)$. The bound gives $N/d^6\ge19683/8192>2$, whereas the target is 128 transversals.

The underlying capacity-preserver mechanism is established in Leonid Gurvits and Jonathan Leake, [Counting Matchings via Capacity Preserving Operators](https://arxiv.org/html/1804.04351), Theorem 4.11. The contribution claimed here is the component-profile application and explicit regimes for this independent-transversal problem, not novelty of the method. Large components unrestricted by the profile (in particular $s_j>1$) are not addressed.
