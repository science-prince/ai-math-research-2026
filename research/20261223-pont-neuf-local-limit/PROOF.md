# Pont–Neuf monomials: local limit, repeats, and a uniform maximum law

Personal research stage for A007473/A007478. All assertions concern a
specified polynomial subalgebra and its distinguished monomial basis,
not the unknown full dimensions or a basis-invariant law on all knot
invariants. The analytic claims below are paper proofs; the finite
threshold-shift lemma is formalized separately.

## Input and claims

Let \(a_0=a_1=0,\ a_2=a_3=1\). For \(m\ge4\), let \(a_m\) count
partitions of \(m+2\) into parts at least two with largest part
\(4\le h\le m\) and \(h\equiv m\pmod2\). These are the non-vacuum,
at-least-two-wall Pont–Neuf generators from the construction and
independence theorem in Dasbach; matching the partition convention
and adding the degree-two and degree-three generators was checked
in the earlier personal result #335. We take from that earlier proof
the estimate
\[
 a_m\sim C m^{-3/2}e^{2\sqrt{Km}},\quad
 C=\pi\sqrt2/48,\qquad K=\pi^2/6.
\]
No new primitive-dimension or partition-parity claim is needed.

Write \(B(q)=\prod_{m\ge2}(1-q^m)^{-a_m}\), \(c_n=[q^n]B(q)\),
\(F(t)=\log B(e^{-t})\), \(H=2C\sqrt\pi/K\),
\(\mu=-F'\) and \(V=F''\). For \(n>0\) take the unique \(t=t_n\)
with \(\mu(t)=n\). Let \(R_{n,r}\) count the distinct generators
having exponent at least \(r\) in a uniformly chosen degree-\(n\)
monomial, and let \(M_n\) be the largest exponent. Then:

1. \(c_n\sim \exp(F(t_n)+nt_n)/\sqrt{2\pi V(t_n)}\). More generally,
   the degree in the Boltzmann model obeys a uniform lattice local limit.
2. For each fixed integer \(r\ge1\),
   \[
   R_{n,r}/\bigl(H(rt_n)^{3/2}e^{K/(rt_n)}\bigr)\longrightarrow1
   \quad\text{in probability}.
   \]
   Equivalently its leading scale is
   \[
   r^{3/2} H^{1-1/r} K^{\,3/2-1/(2r)}
   \frac{n^{1/r}}{(\log n)^{3/2+1/(2r)}} .
   \]
   For instance the number of distinct factors is asymptotic to
   \(K n/\log^2 n\); the number of repeated distinct factors tends
   to infinity at scale \(\sqrt n/\log^{7/4}n\), yet their fraction
   among the factors tends to zero.
3. Uniformly over integers \(d\ge1\),
   \[
   \Pr(M_n\le d)=\exp(-F((d+1)t_n))(1+o(1)).
   \]
   Thus the probability of a squarefree basis monomial is
   asymptotic to \(1/B(e^{-2t_n})\) multiplicatively,
   not just on the logarithmic scale. Also for every \(x>0\),
   \(\Pr(t_nM_n\le x)\to 1/B(e^{-x})\).
   This is a nondegenerate distribution, so the largest exponent
   is on scale \(\log n\), unlike the bulk, which rarely repeats.

## Laplace sums and cumulants

For integer \(j\in\{0,1,2,3\}\), set
\(S_j(t)=\sum_{m\ge2} m^j a_m e^{-tm}\). Then
\[
 S_j(t)\sim H K^j t^{3/2-2j} e^{K/t}.
\]
For completeness the completed square is
\(2\sqrt{Km}-tm=K/t-t(\sqrt m-\sqrt K/t)^2\).
The center is \(m_0=K/t^2\). For
\(v=t^{3/2}(m-m_0)\) bounded, the residual exponential tends to
\(e^{-v^2/(4K)}\), while \(m^{j-3/2}\sim(K/t^2)^{j-3/2}\).
The Riemann mesh is \(t^{3/2}\). On
\([m_0/4,4m_0]\) the residual exponential is bounded by
\(e^{-c v^2}\); below this interval it is \(O(e^{-K/(4t)})\)
with only polynomially many polynomial weights. Above the interval
it is bounded by \(e^{-tm/4}\); splitting this exponent in half
supplies \(e^{-K/(2t)}\) times a summed polynomial bound. These
estimates justify the Gaussian integral \(2\sqrt{\pi K}\).

For \(j=1,2,3\) write \(D_j(t)=(-1)^jF^{(j)}(t)\), thus
\[
 D_j(t)=\sum_{k\ge1} k^{j-1}S_j(kt)\sim S_j(t).
\]
The \(k\ge2\) part is \(O(t^{-j}S_j(2t))\), since \(m\ge2\)
and the weighted geometric-series tail is bounded by
a constant times \(e^{-2tm}(1-e^{-tm})^{-j}\).
Likewise \(F(t)\sim S_0(t)\) by its positive logarithmic expansion.
Consequently \(\mu(t)=D_1(t)\sim S_0(t)m_0\),
\(V(t)=D_2(t)\sim S_0(t)m_0^2\), and
\(D_3(t)/V(t)^{3/2}\to0\). All sums and differentiated sums converge
locally uniformly for \(t>0\). The mean decreases continuously from
infinity to zero because \(V>0\). Taking logarithms of the mean gives
\(t_n\sim K/\log n\) and
\(e^{K/t_n}\sim n t_n^{1/2}/(HK)\), giving the explicit repeat scale.

## Uniform lattice local limit

In the probability model at \(t\), each variable of degree \(m\)
independently has geometric exponent \(G\) with
\(\Pr(G=e)=(1-q_m)q_m^e,\ q_m=e^{-tm}\).
The total degree \(X\) is finite almost surely, has mean \(\mu(t)\)
and variance \(V(t)\), and
\(\Pr_t(X=k)=c_k e^{-tk-F(t)}\) (zero for \(k<0\)).
Conditioning on \(X=n\) assigns equal probability to all degree-\(n\)
monomials. Expanding the logarithm of the characteristic function
\(\phi_t\), with the series convergent absolutely, gives
\[
 \log\phi_t(\theta)
 =i\mu(t)\theta-\tfrac12 V(t)\theta^2
       + O(D_3(t)|\theta|^3),\qquad
 \log|\phi_t(\theta)|\le
 -\sum_m a_m q_m(1-\cos(m\theta)).
\]
The expansion with remainder follows termwise from
\(\log\phi_t=\sum_{m,k}a_m q_m^k(e^{ikm\theta}-1)/k\),
using the cubic Taylor remainder of \(e^{iy}\). The real-part bound
retains just the \(k=1\) term.

Let \(W=\lfloor t^{-3/2}\rfloor\) and take a consecutive band of
\(W\) integer degrees beginning at \(\lceil m_0\rceil\).
Uniformly there \(a_mq_m\ge c S_0(t)/W\), by the one-term estimate
and the same bounded-\(v\) analysis. For \(|\theta|\le 1/(4m_0)\)
these degrees satisfy \(|m\theta|\le 1/2\) when \(t\) is small.
Consequently the modulus is at most \(e^{-c V(t)\theta^2}\).

Here is the consecutive-band phase estimate needed away from zero.
For any starting index \(M\), \(W\) sufficiently large and
\(|\theta|\le\pi\),
\[
 \sum_{j=0}^{W-1}(1-\cos((M+j)\theta))
 \ \ge\ cW\min(1,W^2\theta^2).
\]
Indeed write \(z_j=e^{i(M+j)\theta}\).
By \(|z_i-z_j|^2\le2|z_i-1|^2+2|z_j-1|^2\),
the left-hand side is at least
\((4W)^{-1}\sum_{i,j}(1-\cos((i-j)\theta))\).
For \(|\theta|\le4\pi/W\), keep distances in
\([W/(32\pi),W/(16\pi)]\): for large \(W\) there are
\(\gg W\) integer distances, each with \(\gg W\) pairs, and
\(1-\cos((i-j)\theta)\gg W^2\theta^2\) on those pairs
(including zero trivially). For \(|\theta|\ge4\pi/W\),
the geometric-series bound
\(\left|\sum_{j=0}^{W-1}z_j\right|\le 1/|\sin(\theta/2)|
\le\pi/|\theta|\le W/4\) suffices.
Thus for \(1/(4m_0)\le|\theta|\le\pi\) we have
\(|\phi_t(\theta)|\le e^{-c S_0(t)t}\);
in particular its integral multiplied by \(\sqrt V\) tends to zero.

Change variables to \(u=\theta\sqrt V\) in Fourier inversion.
The centered characteristic function converges to \(e^{-u^2/2}\)
for fixed \(u\), by the Taylor remainder. On the small arc,
\(e^{-c u^2}\) dominates and its cutoff tends to infinity
because \(\sqrt V/m_0\sim\sqrt{S_0(t)}\).
The complement has the vanishing integral just proved.
Therefore the centered transforms (extended by zero outside the
inversion interval) converge in \(L^1\). Since the inversion phase
is unimodular, this gives the uniform estimate
\[
 \sup_{k\in\mathbb Z}\left|
 \sqrt V\,\Pr_t(X=k)
 -(2\pi)^{-1/2}\exp\bigl(-(k-\mu)^2/(2V)\bigr)\right|\to0.
\]
Taking \(t=t_n\) and \(k=n\) proves claim 1.

## Distinct factors and repeat scales

For a list of distinct variables of degrees \(m_i\) with selected
thresholds \(r_i\), a monomial satisfying all thresholds can be
divided by their fixed product. In the conditioned distribution
their exact joint tail, with \(h=\sum_i r_i m_i\), is
\[
 \frac{c_{n-h}}{c_n}
 =e^{-t_n h}\frac{\Pr_{t_n}(X=n-h)}{\Pr_{t_n}(X=n)} .
\]
This is the finite shift proved in Lean, with the counting
consequence used here. The local limit says the probability ratio
is \(1+o(1)\) uniformly for \(h=O(t_n^{-3})\), and bounded by a
universal constant for all integer \(h\).

For a fixed \(r\), put \(A=S_0(rt_n)\). The total weight
\(\sum_{m>t_n^{-3}} a_m e^{-r t_n m}\) is at most
\(t_n^3 S_1(rt_n)=O(t_n A)=o(A)\). Applying the joint tail first
to one variable and then to each ordered pair of distinct variables
shows
\(\mathbb E R_{n,r}\sim A,\ \mathbb E[R_{n,r}(R_{n,r}-1)]\sim A^2\).
For pairs the contribution involving a long degree is \(o(A^2)\)
by the uniform bound, and dropping diagonal weights costs at most
\(A\) because the per-variable weight is at most one.
Since \(A\to\infty\), the normalized variance tends to zero,
giving claim 2.

## Uniform bounded-exponent law

For \(d\ge1\) put \(s=d+1\). In the model with every exponent
truncated to \(0,\ldots,d\) and normalized separately (with the
same \(q_m\)), write \(X_d\) for the degree. The partition function
is \(\exp(F(t)-F(st))\), so the mean and variance are
\(\mu_d=\mu(t)-sD_1(st)\) and \(V_d=V(t)-s^2 D_2(st)\).
Its characteristic-log Taylor error is bounded by
\(O((D_3(t)+s^3D_3(st))|\theta|^3)\).

For each \(j=1,2,3\) and all \(s\ge2\),
\(s^jD_j(st)=O(D_j(2t))\), uniformly as \(t\downarrow0\).
To see this split degrees at \(m=j/(2t)\). Above this split,
the function \(s^j e^{-kstm}\) is nonincreasing on \(s\ge2\)
for all \(k\ge1\). Below the split, use
\(\sum_{k\ge1} k^{j-1}e^{-ky}=O(y^{-j})\) for \(y>0\)
(from the geometric sums for \(j=1,2,3\)). This bounds the
small-degree contribution by
\(O(t^{-j}\sum_{m<j/(2t)}a_m)=t^{-O(1)}e^{O(t^{-1/2})}\),
negligible against \(D_j(2t)\). In particular
\(\mu-\mu_d=O(D_1(2t))=o(\sqrt V)\) because the ratio is
\(O(t^{3/4})\); \(V_d/V\to1\), and the standardized Taylor
errors tend to zero, all uniformly.

For the Fourier estimates, in each bounded coordinate let \(p_0,p_1\)
be the masses at 0 and 1. The identity expressing
\(1-|\mathbb E e^{im\theta G}|^2\) as the expected
\(1-\cos(m\theta(G-G'))\), with independent \(G'\), gives the bound
\(\log|\mathbb E e^{im\theta G}|
\le-p_0p_1(1-\cos(m\theta))\).
On the consecutive central band \(p_0p_1\ge(1-q_m)^2q_m\ge c q_m\)
uniformly in \(d\ge1\). The two arc estimates and the Fourier
argument therefore apply uniformly, with \(V\) as the normalization.
At \(t_n\), \(n\) differs from the capped mean by \(o(\sqrt V)\)
uniformly, so the exact-degree probabilities for capped versus
uncapped models have ratio \(1+o(1)\), uniformly. Dividing their
partition functions proves claim 3, including its limit with
\(d=\lfloor x/t_n\rfloor\) by continuity of \(F\) on \((0,\infty)\).
