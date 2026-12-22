# A second-order lower growth bound for finite-type knot invariants

Original queue #26/#27 (OEIS A007473/A007478). Paper proof with a strict Lean
audit of the finite matching, degree restrictions, and padding core. This
is a stage result, not the exact dimensions or a live Left to Solve result.

Let $A_n$ be the dimension of the degree-$n$ unframed rational chord-diagram
algebra, or equivalently the dimension of the degree-$n$ associated graded
of rational finite-type knot invariants. The classical rational structure
theorem gives a symmetric algebra on the homogeneous primitive spaces.
Put
$$
 K=\pi^2/6,qquad \beta=2\sqrt K,qquad L=\log n,qquad
 D=\frac{\sqrt{3\pi}}{12}.
$$
There is an explicit graded polynomial subalgebra whose degree dimensions
$c_n\le A_n$ satisfy
$$
 \log c_n=\frac{Kn}{L}
  +\frac{K n\log L}{2L^2}
  +K(1+\log D)\frac{n}{L^2}
  +o(n/L^2).
$$
Thus this is a lower bound for the exact-degree dimension, and also for
the cumulative unframed dimension (A007473). No matching upper bound for
the full algebra is claimed. The leading $Kn/L$ lower-bound scale and
constant were already obtained in §14.5.3 of Chmutov–Duzhin–Mostovoy.
The argument below gives finer asymptotics for this particular
subalgebra, not a priority claim for lower bounds in general.

## 1. Select a genuine subalgebra; exclude vacuum diagrams

For $m\ge4$, let $b_m$ count partitions of $M=m+2$ into parts at least
two with largest part $r$ satisfying
$$
       r\equiv m\pmod2,\qquad 4\le r\le m .
$$
By conjugating the partition, the maximum now occurs at least twice,
and there are $r=k+2$ positive entries. Subtract one from every entry
and write the result as
$$
 0\le a_1\le\cdots\le a_k\le b,\quad
 (a_1,\ldots,a_k,b,b),\quad
 u=\textstyle\sum_i a_i+2b=m-k .
$$
The stated range gives $k\ge2$, and the parity and upper end of the
range give even $u\ge2$. This is the non-vacuum part of Dasbach's
Pont-Neuf construction (Example 3.7, Theorem 5.1 and the conjugation
argument of Theorem 5.2, arXiv:math/9806086v1). Within fixed $(k,u)$
the diagrams are independent by the published theorem. Distinct $k$
for the same $m$ have distinct leg numbers $u$, so they lie in
different homogeneous summands of the Jacobi-diagram space. Their
images are primitive and independent. The passage to the unframed
algebra removes the degree-one primitive, not the ones of degree at
least two. Add one primitive generator each in degrees 2 and 3 (known
nonzero dimensions), and no degree-one generator. The chosen
generators lie in independent degrees/subspaces and freely generate
the required subalgebra.

Scope pitfall: the raw partition condition without the upper bound
would include the single-part partition $(m+2)$. It conjugates to
all parts equal to one, so that $u=0$ after subtraction. A closed
trivalent component is a vacuum diagram, not allowed in the ordinary
knot algebra. In degree 4, the raw candidates are $(6),(4,2),(2,2,2)$,
three against the known primitive dimension two; $(6)$ is the
vacuum case. Our conservative $r\ge4$ also omits the low-loop
boundary cases (e.g. $(2,2,2)$); it does not claim that these valid
boundary diagrams vanish. This count convention does not challenge
Dasbach's published asymptotic lower bound.

## 2. The largest-part parity is asymptotically fair

Let $P_2(M)$ be the number of partitions of $M$ with no ones.
The standard partition asymptotic (as in Dasbach Theorem 4.1(2)) is
$$
 P_2(M)\sim\frac{\beta}{8\sqrt3}M^{-3/2}e^{\beta\sqrt M}.
$$
We show both parities of the largest part have asymptotically half
the count. On an even-largest partition with largest $r\ge4$ and
at least one 3, raise one copy of $r$ by one and change a 3 to a 2.
The sum stays fixed and the new odd largest part is unique. Conversely,
on an odd-largest partition with unique largest $r'\ge5$ and
at least one 2, lower the largest by one and change a 2 to a 3.
All other parts were at most $r'-1$, so they do not exceed the
restored even maximum, even if a tie is created. These maps are
inverse, including when the starting even maximum is repeated.
The small-max exceptions (largest at most 3) have $O(M)$ members.
For $j=2,3$, the count with no part $j$ is
$P_2(M)-P_2(M-j)=o(P_2(M))$, by deleting one $j$ from partitions
containing it and applying the stated asymptotic. It remains to
control repeated maxima.

Set $T=\lfloor 3\sqrt M\log M/(4\beta)\rfloor$ and
$t_0=\sqrt{K/M}=\beta/(2\sqrt M)$. The number of partitions with
maximum $\le T$ is at most
$$
 e^{M t_0}\prod_{j=1}^{T}(1-e^{-t_0 j})^{-1}
 \le \exp\left(\beta\sqrt M-
     \frac{e^{-t_0(T+1)}}{1-e^{-t_0}}\right).
$$
For the last inequality use the decreasing-function integral bound
$\sum_{j\ge1}-\log(1-e^{-tj})\le K/t$, obtained by integrating
the positive exponential expansion, and
$\sum_{j>T}-\log(1-e^{-tj})\ge\sum_{j>T}e^{-tj}$.
The subtracted term is of order $M^{1/8}$, so the small-max
bound is $o(P_2(M))$. For a repeated maximum $r>T$, peel off
two largest parts. For $r\le M/4$, the partition asymptotic is
uniformly bounded by
$$
 P_2(M-2r)/P_2(M)\le C_1 e^{-\beta r/\sqrt M}.
$$
Indeed $M-2r\ge M/2$ bounds the polynomial-factor ratio, and
$\sqrt{M-2r}\le\sqrt M-r/\sqrt M$. The sum for $r>T$ of these
bounds is $O(\sqrt M e^{-\beta T/\sqrt M})=O(M^{-1/4})$.
For $r>M/4$ use $P_2(M-2r)\le e^{\beta\sqrt{M/2}}$ by the
same unrestricted product and integral (including the empty
partition); multiplying by $M$ is still negligible.
Thus ties are negligible. The cutoff $4\le r\le m$ drops only
small maxima and the singleton partition from the selected parity:
largest $m+1$ would have the wrong parity (and a remainder of one).
As shifting $M$ by two does not change the leading constant,
$$
 b_m\sim C m^{-3/2}e^{\beta\sqrt m},\qquad C=\frac{\pi\sqrt2}{48}.
$$

## 3. The degree-window saddle has a calculable prefactor

Use only the controlled family here, not the unknown full primitive
dimensions. Write
$$
 B(q)=\prod_{m\ge4}(1-q^m)^{-b_m},\qquad f(t)=\log B(e^{-t}).
$$
The series and its derivatives converge locally uniformly for $t>0$
by the displayed subexponential estimate. In particular
$$
 \mu(t)=-f'(t)=\sum_{m\ge4}\frac{m b_m e^{-tm}}{1-e^{-tm}},\qquad
 V(t)=f''(t)=\sum_{m\ge4}\frac{m^2 b_m e^{-tm}}{(1-e^{-tm})^2}.
$$
For $j=0,1,2$, the Laplace sum
$$
 S_j(t)=\sum_{m\ge4}m^j b_m e^{-tm}
 \sim 2C\sqrt\pi\,K^{j-1}t^{3/2-2j}e^{K/t}
$$
follows from completing the square
$$
 \beta\sqrt m-tm=K/t-t(\sqrt m-\sqrt K/t)^2.
$$
Here $m_0=K/t^2$ is the center and $v=t^{3/2}(m-m_0)$
is the rescaled lattice coordinate. On bounded $v$-intervals
the weight after factoring $e^{K/t}$ tends to
$e^{-v^2/(4K)}$, uniformly. The powers in the prefactor come
from $m^{j-3/2}\sim K^{j-3/2}t^{3-2j}$, lattice mesh
$t^{3/2}$, and the Gaussian integral $2\sqrt{\pi K}$.
To justify extending the Riemann sum, in $m\in[m_0/4,4m_0]$,
$\sqrt m+\sqrt{m_0}\asymp1/t$, giving an integrable majorant
$O(e^{-c v^2})$ and uniform prefactor bounds. Below $m_0/4$
there is a fixed $e^{-K/(4t)}$ factor and only polynomially
many terms of polynomial size, after factoring $e^{K/t}$.
Above $4m_0$, $t(\sqrt m-\sqrt{m_0})^2\ge tm/4$;
splitting the latter bound in half leaves $e^{-K/(2t)}$
times a polynomially bounded sum. These estimates also handle
all bounded $m$, independent of the asymptotic error there.

In the central and upper regions $m\ge m_0/4$, $e^{-tm}$
is exponentially small in $1/t$, so the denominators in
$\mu,V$ and the ratio $-\log(1-e^{-tm})/e^{-tm}$ equal
$1+o(1)$ uniformly. In the lower region their contributions
are bounded by $O(t^{-2})$ times the previous negligible
estimates (use $1/(1-e^{-x})\le1+1/x$). Thus, with
$H=2C\sqrt\pi/K$,
$$
 f(t)\sim H t^{3/2}e^{K/t},\quad
 \mu(t)\sim HK t^{-1/2}e^{K/t},\quad
 V(t)\sim HK^2t^{-5/2}e^{K/t}.
$$

## 4. Remove the coefficient-extraction error using reserved generators

For large integer $n$, take $\Delta=n^{2/3}$ and the unique
positive $t$ with $\mu(t)=n-2\Delta$. The mean is strictly
decreasing with range $(0,\infty)$, by the variance and asymptotic
formulas. The distribution
$$
 \Pr(X=j)=[q^j]B(q)\,e^{-tj-f(t)}
$$
has mean $\mu$ and variance $V$. With $s=K/t$,
$$
 L=s+\tfrac12\log s+\log(H\sqrt K)+o(1),
 \qquad
 t=\frac K L+
    \frac K{L^2}\big(\tfrac12\log L+\log(H\sqrt K)\big)
    +o(L^{-2}).
$$
We have $V(t)=O(nL^2)=o(\Delta^2)$, so with probability $1-o(1)$
the integer $X$ lies in $[n-3\Delta,n-\Delta]$. Each monomial
of $B$ in this interval maps injectively into degree $n$ by
padding with a fixed monomial in the reserved degree-two and
degree-three generators: every integer gap at least two is
$2a+3b$. Erasing the two reserved variables recovers the original
monomial. Therefore
$$
 \log c_n\ge f(t)+t(n-3\Delta)+\log(1-o(1)).
$$
Conversely, positivity of the coefficients in
$B(q)/[(1-q^2)(1-q^3)]$ gives
$\log c_n\le f(t)+nt+O(\log(1/t))$. Since
$t\Delta=o(n/L^2)$ and
$f(t)\sim \mu(t)t^2/K\sim K n/L^2$, this proves the stated
expansion. In particular the Gaussian-width summation preserves
the positive $\log\log n$ correction, and no exact local limit
theorem or cancellation assumption for $B$ is used.

The constant inside the logarithm is
$H\sqrt K=2C\sqrt\pi/\sqrt K=\sqrt{3\pi}/12=D$.
For cumulative dimensions, the same subalgebra is sufficient
because the cumulative dimension is at least $A_n\ge c_n$.
The exact primitive and total OEIS values remain unresolved.
