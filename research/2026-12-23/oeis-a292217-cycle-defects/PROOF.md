# Aliquot cycle residues, rare divisibility defects, and the Borho four-cycle family

**Scope:** Original list #87, OEIS A292217 / Left to Solve oeis-a292217. This is a personal-stage paper theorem with a checked arithmetic core. It does not settle infinitude of sociable minima, the limiting proportion of good cycles counted by minimum, or any official submission.

Let \(\sigma(n)=\sum_{d\mid n}d\) and \(s(n)=\sigma(n)-n\). A sociable cycle here consists of \(k\ge3\) distinct positive vertices, \(s(n_i)=n_{i+1}\) with indices modulo \(k\). Write \(S=\sum n_i\), \(y_i=\sigma(n_i)=n_i+n_{i+1}\). The map is deterministic, so two distinct cycles do not share vertices. Cycle counts below use one representative per rotation.

## 1. Exact residue spectrum of the cycle identity

Always \(\sum y_i=2S\). When \(k\) is even, each of the two alternating halves of the \(y_i\) sums to \(S\). When \(k\) is odd, \(\sum(-1)^iy_i=2n_0\). These identities follow by counting the contributions of the adjacent \(n_i\)'s. Odd-cycle alternating congruences already appear in Pollack's odd-order argument; the following applies also to an arbitrary prescribed set of edge labels.

Over \(\mathbb Z/m\), prescribe the \(y_i\). The recurrence determines
\[
x_i=(-1)^i x_0+\sum_{j<i}(-1)^{i-1-j}y_j.
\]
Put \(T=\sum_{j=0}^{k-1}(-1)^j y_j\). For even \(k\), there are \(m\) cyclic solutions exactly when \(T=0\), otherwise none; their sums are the same and equal to \(\sum_{i\ {\rm even}}y_i\). For odd \(k\), the condition is \(2x_0=T\). It has \(\gcd(2,m)\) solutions iff this gcd divides an integer representative of \(T\), and no solutions otherwise. In the two-solution case, the two representatives differ by \(m/2\) at every vertex and their total sums differ by \(m/2\), since \(k\) is odd. In particular odd-cycle edge labels modulo 10 alone can leave the two possible sums modulo 10 five apart. Edge labels modulo 20 unambiguously give \(S\bmod 10\) by \(2S=\sum y_i\). These statements classify the linear compatibility, not whether labels are realised by the aliquot map.

Say that \(n_i\) has a \(q\)-defect when \(q\nmid \sigma(n_i)\) for an odd prime \(q\). If \(q\nmid S\), an even-length cycle has at least one defect in each alternating half, hence at least two. An odd-length cycle with one defect may be rotated so the defect is \(n_0\). Then \(\sigma(n_0)\equiv 2n_0\not\equiv0\bmod q\), so \(q\nmid n_0\). These are necessary conditions, not existence statements.

An odd \(S\) requires one of two disjoint scenarios. A mixed-parity cycle contains an odd vertex followed by an even one; its \(\sigma\) is odd, so this odd vertex is a square. In an all-odd cycle with \(S\) odd, \(k\) is odd. All \(\sigma(n_i)\) are even, but they cannot all be divisible by 4 because the alternating identity would force \(4\mid2n_0\). Thus some all-odd vertex has \(v_2(\sigma(n_i))=1\). An all-even cycle never has odd \(S\). The elementary prime-power criterion underlying this split is that \(\sigma(n)\) is odd exactly if \(n=2^a u^2\) with \(u\) odd, equivalently \(n\) is a square or twice a square.

## 2. Ambient defect counts, exact valuation levels and the parity cost

All asymptotics in this section are for ambient integers, not for sampling sociable cycles. Write \(L=\log X\), \(\ell=\log\log X\), and fix an odd prime \(q\). Let
\[
D_q(X)=\#\{n\le X:q\nmid\sigma(n)\},\qquad
J_q(X)=\#\{n\le X:q\nmid n,\ \sigma(n)\equiv2n\bmod q\}.
\]
Set \(\alpha_0=(q-2)/(q-1)\), and let
\[
C_q=\frac1{\Gamma(\alpha_0)}\lim_{t\downarrow1}\zeta(t)^{-\alpha_0}
             \sum_{q\nmid\sigma(n)}n^{-t}.
\]
Then \(C_q>0\) and
\[
D_q(X)\sim C_q X L^{-1/(q-1)},\qquad J_q(X)\sim D_q(X)/q.                 \tag{1}
\]
More generally, for fixed \(r\ge0\),
\[
\#\{n\le X:v_q(\sigma(n))=r\}
 \sim C_q\,\frac{\ell^r}{r!\,q^r}\,X L^{-1/(q-1)}.                       \tag{2}
\]

Here are the joint levels. Fix \(k\ge1,r\ge0\). Let
\[
B(w)=\frac12\left(\alpha_0+\sum_{h=1}^r q^{-h} w^h\right),\qquad
H_0(w)=\sum_{\substack{n=2^a u^2\\a\ge0,\ u\ {\rm odd}}}
                  \frac{w^{v_q(\sigma(n))}}n .
\]
The series for \(H_0\) is absolutely convergent for \(|w|\le1\). Then
\[
\begin{split}
\#\{n\le X:v_2(\sigma(n))=k,\ v_q(\sigma(n))=r\}
 =\frac X L\left(
 \frac{\ell^{k-1}}{(k-1)!}[w^r]\big(H_0(w)B(w)^k\big)
 +o(\ell^{k-1})\right).                                                \tag{3}
\end{split}
\]
For odd \(n\), simply remove the \(a>0\) terms in \(H_0\); the same \(B(w)\) works. Without the \(q\)-condition, replace \(B(w)\) by \(1/2\), and \(H_0\) by its whole weight, \(\pi^2/4\) (all integers) or \(\pi^2/8\) (odd integers). In particular
\[
\#\{n\le X:n\text{ odd},\ v_2(\sigma(n))=1\}
 \sim \frac{\pi^2}{16}\frac X L.                                       \tag{4}
\]

**Proof.** The indicator in \(D_q\) is multiplicative; for \(p\ne q\), its prime coefficient is \(1\) except at \(p\equiv-1\bmod q\), where it is 0. Its Dirichlet series is \(\zeta^{\alpha_0}\) times an analytic factor at 1 of positive value. This follows from expanding the prime coefficient in the characters of the fixed modulus \(q\); the higher prime-power corrections have an absolutely convergent product near 1 and the real product after the pole is removed has positive limit. Selberg–Delange gives the first estimate in (1). At \(q\) the local factor is \((1-q^{-t})^{-1}\), since \(\sigma(q^a)\equiv1\bmod q\). Restricting \(q\nmid n\) therefore multiplies the leading constant by \(1-1/q\). On these units with nonzero \(\sigma(n)\bmod q\), the ratio \(\rho(n)=\sigma(n)n^{-1}\bmod q\) is multiplicative. For any multiplicative character \(\chi\), the first-order exponent for the weighted count is the average of \(\chi(1+p^{-1})\) over the \(q-2\) unit classes \(p\ne-1\), with the excluded class contributing 0. The map \(p\mapsto1+p^{-1}\) permutes the units other than 1. Thus the exponent is \(\alpha_0\) for the principal character and \(-1/(q-1)\) for every nonprincipal character. The latter's sums are \(O(XL^{-1-1/(q-1)})\); orthogonality yields uniform leading distribution on the \(q-1\) ratios. The class \(\rho(n)=2\) contributes \((1-1/q)/(q-1)=1/q\) of \(D_q\); integers divisible by \(q\) are not included. This proves (1).

For the coefficient estimates put weight \(z^{v_2(\sigma(p^e))}w^{v_q(\sigma(p^e))}\) on \(p^e\), setting it to zero if either valuation exceeds its fixed target \(k,r\). The constant at \(e=0\) is 1. The truncation leaves every coefficient sought unchanged, since both valuations add over coprime multiplication and are nonnegative. With only the \(q\)-valuation weighted use just \(w\) and its truncation. The resulting first prime coefficient for \(p\ne2,q\) depends only on a fixed residue class modulo \(2^{k+1}q^{r+1}\). Orthogonality expands it in Dirichlet characters, and for the joint problem CRT gives the pole exponent
\[
\alpha(z,w)=\left(\sum_{j=1}^k 2^{-j}z^j\right)
                  \left(\alpha_0+\sum_{h=1}^r q^{-h}w^h\right).
\]
In fact among 2-adic unit classes, \(v_2(p+1)=j\) has proportion \(2^{-j}\), and among \(q\)-adic units \(v_q(p+1)=h\ge1\) has proportion \(q^{-h}\), with proportion \(\alpha_0\) at 0. For the \(q\)-only problem the pole exponent is the second factor.

For completeness, the fixed-modulus Selberg–Delange hypotheses are seen by factoring the Dirichlet series into \(\zeta(t)^\alpha\), a finite product of nonprincipal Dirichlet \(L(t,\chi)\)'s to the character-expansion powers, and a remainder Euler product. After the first prime terms cancel, the infinite remainder is absolutely locally normally convergent for \(\operatorname{Re}t>1/2\), uniformly on small closed polydiscs of the markers. The finitely many omitted primes are kept as analytic Euler factors (their local series converge for \(\operatorname{Re}t>0\)); the odd-only variant omits the Euler factor at 2. Choose the usual zero-free region with a sufficiently small constant for this fixed finite collection of \(L\)'s and use the logarithm branches continued from \(t>1\). The finite products and analytic remainder meet the standard fixed-modulus bounds. The first Selberg–Delange term, uniform on the polydisc, is
\[
X L^{\alpha-1} \frac{G(1;z,w)}{\Gamma(\alpha)}
 +O\!\left(X L^{\sup\operatorname{Re}\alpha-2}\right),
\]
with \(G\) the normalized analytic factor (the corresponding expression with only \(w\) for the marginal). This fixed-family formula is valid also near \(\alpha=0\), using the entire reciprocal gamma. Choose marker radii so that \(\sup\operatorname{Re}\alpha < \alpha(0)+1/2\); the factor from Cauchy coefficient extraction is fixed, so the error is smaller than the stated terms.

For the \(q\)-only count, \(\alpha(w)=\alpha_0+w/q+O(w^2)\) when \(r\ge1\), and \(G(1;0)/\Gamma(\alpha_0)=C_q\). Thus the highest \(\ell\)-power at coefficient \(w^r\) is \(\ell^r/(r!\,q^r)\); \(r=0\) is (1). In the joint case \(\alpha=zB(w)+O(z^2)\), the Euler product at \(z=0\) is the absolutely convergent series \(H_0(w)\) up through \(w^r\), and \(1/\Gamma(\alpha)=\alpha+O(\alpha^2)\). Extracting \(z^k\) yields a polynomial of degree at most \(k-1\) in \(\ell\), with top coefficient \(G(1;0,w)B(w)^k/(k-1)!\). This proves (3), with the displayed main-plus-little-o interpretation even at any zero coefficient. The unrestricted 2-adic case is the same factorization with only the \(z\)-marker. This use of classical Selberg–Delange and the CRT is on paper, not part of the Lean core.

### The explicit 2-and-5 dependence

For \(s=1,2\), set
\[
E_s=\prod_{p\equiv1\bmod5}
       \left(1-\frac{p^{-2s}(1-p^{-s})}{1-p^{-5s}}\right)>0.
\]
For each fixed \(k\ge1\), the proportion of \(5\nmid\sigma(n)\) within \(v_2(\sigma(n))=k\) tends to \((14/15)E_2(3/4)^k\); within the odd members of this class it tends to \(E_2(3/4)^k\). This follows from (3) at \(r=0\) divided by its version without the \(q\)-constraint: the per-level \(B\)-factor ratio is \(3/4\), and the \(H_0\)-ratio is as follows. For \(n=2^a u^2\), \(5\mid\sigma(2^a)\) iff \(a\equiv3\bmod4\). For an odd prime \(p\equiv1\bmod5\), \(5\mid \sigma(p^{2e})\) iff \(e\equiv2\bmod5\); \(p=5\) and the other odd primes cannot contribute a factor 5, since the relevant multiplicative orders \(2,4\) cannot divide \(2e+1\). In the \(1/n\) weight, the excluded fraction for 2 is \(\sum_{a\equiv3(4)}2^{-a}/\sum_{a\ge0}2^{-a}=1/15\), and the odd-prime product ratio is \(E_2\).

For \(k=0\), counting the actual members \(n=2^a u^2\) instead of weighting by \(1/n\) gives limiting proportions \((1-(\sqrt2-1)/3)E_1\) (all), \(E_1\) (odd only). Indeed the restrictions at a finite set of odd primes factor by CRT in the odd \(u\)'s with \(u\le\sqrt{X/2^a}\), and the discarded tail is bounded by a constant times \(\sum_{p>P}p^{-2}\) in proportion, since excluded \(u\)'s are divisible by \(p^2\). The sum over \(a\) is dominated by the convergent weights \(2^{-a/2}\). The excluded 2-fraction is then \((\sqrt2-1)/3\). These formulas show that simply multiplying ambient 2-adic and 5-adic probabilities would miss a dependence concentrated on the fixed low 2-valuation levels.

## 3. Consequences for bounded maxima and restricted lengths

For \(q\) odd prime, let \(F_q(X)\) be the number of cycles with \(\max n_i\le X\) and \(q\nmid S\), and \(A_q(X)\) the number among them with only one \(q\)-defect. Disjointness and the exact witness in §1 give \(A_q(X)\le J_q(X)\) and \(2F_q(X)-A_q(X)\le D_q(X)\). Therefore
\[
F_q(X)\le \big((q+1)/(2q)+o(1)\big)D_q(X).
\]
For even-length cycles alone the simpler bound is \(D_q(X)/2\). Odd-sum cycles contribute at most the count of odd squares plus that in (4), hence at most \((\pi^2/16+o(1))X/\log X+O(\sqrt X)\). Taking the union of the two failure conditions gives
\[
\#\{\text{cycles with }\max n_i\le X,\ 10\nmid S\}
 \le (3/5+o(1))C_5 X(\log X)^{-1/4}.                                  \tag{5}
\]
This is an upper bound on an absolute count, not a normalized probability.

A restricted minimum-cutoff consequence can also be deduced. Suppose only cycles of length at most \(K(X)=o(\log_2 X/\log_4 X)\) are counted, and their minimum is at most \(X\); \(\log_j\) denotes the \(j\)-fold iterated logarithm. Put \(T=4\log_3 X\) and \(Y=XT^{K(X)}=X(\log X)^{o(1)}\). If a cycle first crosses above \(Y\), some immediately preceding vertex \(n\le Y\) must have \(s(n)/n>T\), for otherwise its prefix from the minimum would never exceed \(XT^{K(X)}\). One such witness per cycle is distinct. The Erdős upper tail for \(\sigma(n)/n\) used in Pollack's Lemma 1 bounds these exceptional cycles by \(O_A(Y/(\log X)^A)\) for each fixed \(A>0\): its exponent contains \(\exp((e^{-\gamma}+o(1))T)\), which dominates \(\log_2 X\) by a power (the cited lemma is uniform in the counting cutoff). For the other cycles use (5) at \(Y\). It follows that for each fixed \(\epsilon>0\), the restricted bad minimum-count is \(O_\epsilon(X/(\log X)^{1/4-\epsilon})\) as \(X\to\infty\) for each such length cutoff. This does not cover arbitrarily long cycles; even a bound on absolute bad counts would need comparison with a lower bound for the number of minima to prove the requested limit.

## 4. Borho families: sum identity and exact congruence table

Use the standard four-cycle parameterization as in Borho and Moews–Moews. Write \(a,b>0\) for the bases, \(A=\sigma(a), B=\sigma(b)\), \(D=aB+bA-AB>0\), and \(d,e>0\) with \(de=ab\). Put \(T=a+b+d+e\). The candidate primes for \(j=d,e\) are
\[
p_j+1=B(a+j)/D,\qquad q_j+1=A(b+j)/D.
\]
Assume \(p_d,p_e\) are distinct primes coprime to \(a\), \(q_d,q_e\) likewise to \(b\), and \(r,u\) with
\[
r+1=ABbT/D^2+B(a-b)/D,\quad
u+1=ABaT/D^2+A(b-a)/D
\]
are primes coprime to \(a,b\) respectively. When the four candidates \(x=ap_dp_e,\ y=ar,\ z=bq_dq_e,\ w=bu\) are distinct they form a four-cycle (the conditional formulas are those for this family). In particular
\[
x+y=A(p_d+1)(p_e+1),\quad z+w=B(q_d+1)(q_e+1).
\]
Using \((a+d)(a+e)=aT,\ (b+d)(b+e)=bT\) and adding proves the precise identity
\[
D^2 S=ABT(aB+bA),\qquad S=x+y+z+w.                                    \tag{6}
\]
One can also recover the \(r+1,u+1\) formulas by subtracting \(x,z\) and using \(D=aB+bA-AB\). If all six auxiliary primes are odd, the first pair of vertices has the parity of \(a\), the other pair that of \(b\), so \(S\) is even. If \(5\mid D\), (6) remains valid and its valuation is \(v_5(S)=v_5(ABT(aB+bA))-2v_5(D)\); the unit-denominator table must not be applied then.

For \(5\nmid D\) and all auxiliary primes different from 5, reduce the six parameters \(a,b,A,B,d,e\) modulo 5. Filter \(de=ab\), \(D\ne0\), and the six numerator nonzero conditions
\[
\begin{gathered}
 B(a+d)-D,\ B(a+e)-D,\ A(b+d)-D,\ A(b+e)-D,\\
 ABbT+B(a-b)D-D^2,\quad ABaT+A(b-a)D-D^2 .
\end{gathered}
\]
Then mark failure when \(ABT(aB+bA)\ne0\). Enumeration of these explicit finite polynomial predicates gives the counts below for each fixed ordered pair \((a,b)\), not totals across a row:

| Condition modulo 5 | Eligible tuples per pair | Sum not divisible by 5 per pair |
|---|---:|---:|
| \(a=b=0\) | 88 | 0 |
| Exactly one of \(a,b\) is zero | 51 | 33 |
| \(a=b\ne0\) | 51 | 6 |
| \(b=-a\ne0\) | 52 | 4 |
| Both units, \(b\notin\{a,-a\}\) | 48 | 0 |

The sum over the 25 pairs is 1,292 eligible formal tuples, 304 bad, with 40 bad tuples among pairs where both bases are units. All rows are computed in the Lean core by kernel reduction and replayed by two independent Python enumerators (one using modular inverses and the four cyclic edge identities, the other solving \(de=ab\) for each \(d\) and testing the six cross-multiplied polynomials). These local counts do not predict frequencies in the actual prime-generated family.

Catalogued cycle number 66 in the Moews listing verifies that even the classic construction can fail mod 10. Its \((a,b,A,B,D,d,e)\) are \((171710,71806,387072,129024,7225344,3122,3949330)\) and the six auxiliary primes in the order \(p_d,p_e,q_d,q_e,r,u\) are \(3121,73589,4013,215417,288231067,689238587\). Exact replay confirms its sum \(200494495531008\equiv 8\bmod10\), with \((a,b)\equiv(0,1)\bmod5\) and \(D\) a unit. Thus it lies in a one-zero row, not a unit–unit row. This is re-verification of a known cycle, not a discovery or a contradiction of the conjectural limit. The first known cycle, of length 5 and minimum 12496, actually sums to 71056 (not 71506 as transposed in the open formalization draft; both are 6 modulo 10).

## 5. Reproducible finite controls and remaining scope

Two independent divisor/sigma sieves and two cycle extractors give identical exact results for cycles wholly contained in \([1,8{,}500{,}000]\). There are 7 with length greater than 2, of which 3 pass mod 10. Their (minimum, length, maximum, sum) values are:

| Minimum | Length | Maximum | Sum |
|---:|---:|---:|---:|
| 12496 | 5 | 15472 | 71056 |
| 14316 | 28 | 629072 | 5716200 |
| 1264460 | 4 | 1727636 | 5845140 |
| 2115324 | 4 | 3649556 | 11880232 |
| 2784580 | 4 | 3707572 | 13128696 |
| 4938136 | 4 | 5753864 | 21619440 |
| 7169104 | 4 | 8292568 | 30520764 |

This calculation does not claim completeness for the different set of cycles whose **minimum** is at most \(8{,}500{,}000\); a trajectory that exits the range may return. Perfect numbers and amicable pairs are excluded throughout. The ambient estimates, restricted-minimum corollary, finite checks and congruence classification give no lower bound for the total number of sociable minima and do not imply the registered proposition.
