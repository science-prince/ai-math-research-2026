# Bivariate Taylor interpolation and a sharper cubic base window

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Mathematical strengthening with two exact endpoint replays; not a complete Lean proof or a stock check.

**Theorem.** A hypothetical solution to \(p^3-p=q^m-q\), where \(p>q\) are odd primes and \(m\ge14\) is even, has \(q<750^3=421875000\). This improves the first-billion paper bound for the exact cubic leaf. The already checked finite replay through \(10^9\) suffices; this document claims no new base interval was swept.

## 1. Setup, actual common minor and centered capacities

Assume for a contradiction \(t=q^{1/3}\ge750\) and put \(x=\log t>x_0=6.62\). As in the direct proof, write \(\beta=-u\) for the real root of \(X^3-X+q\), where \(t<u<t+1/(3t)\). All three roots have modulus between \(t-1/t\) and \(u\): the nonreal modulus squared is \(u^2-1>t^2-1>(t-1/t)^2\). Also \(t^m<p<t^m+1\), from \(0<p^3-q^m=p-q<p^3-(p-1)^3\). Let \(s=\pm1\) be \(p\) modulo \(q\). Retain the directly constructed unit and norm-one elements
\[
 U=(\beta-s)^m/(p-\beta),\qquad
 \alpha_1=U^3,\qquad \alpha_2=(\beta-s)^3/(-q),\qquad B=(p-\beta)^3/q^m,\quad
 \alpha_1=\alpha_2^m/B.
\]
Their integrality, unit statements and \(U\equiv s\) on the cubic order evaluation \(\beta\mapsto0\bmod q\) also follow from the archived ideal-free proof, so no regulator or height result is needed.

For the three embeddings use
\[
 \ell_i=2\operatorname{Log}(1-s/\beta_i)-\operatorname{Log}(1+s/\beta_i),\quad
 \lambda_i=3\operatorname{Log}(1-\beta_i/p)+\log(p^3/q^m)
\]
and \(m\ell_i-\lambda_i\) for a logarithm of \(\alpha_{1,i}\). Here the capitalized logs use the power series around 1, with the argument displacement of modulus below 1. These satisfy
\[
 |\ell_i|<3.005/t,\quad |\lambda_i|<5t^{1-m}<.001,\quad |\ell_{\rm real}|>1/t. \tag{1}
\]
Indeed, \(1/|\beta_i|<1.000002/t<1/749\); the power series bounds \(|\operatorname{Log}(1+z)|\le |z|/(1-|z|)\) and \(3(1.000002)/(1-1/749)<3.005\) give the first inequality. For the second use \(u<1.000001t\), \(3u/(p-u)<4t^{1-m}\), and \(\log(p^3/q^m)\le(p-q)/q^m<2t^{-2m}<t^{1-m}\). For the third, the real log is \(2\log(1+s/u)-\log(1-s/u)\), with magnitude \(>2/(u+1)\) for \(s=1\) and \(>2/u\) for \(s=-1\); both exceed \(1/t\).

The real value of \(U\) is positive and is not 1, since \(m|\ell_{\rm real}|>|\lambda_{\rm real}|\). Let \(\gamma\) be \(U\) or \(U^{-1}\) with real value \(>1\); either has residue \(s\) at the cubic order evaluation. The integer norm of \(\gamma-s\) is nonzero, positive, and divisible by \(q\). The two nonreal values of \(\gamma\) have modulus \(\gamma^{-1/2}\) because its norm is 1. Thus \(q\le \operatorname{Norm}(\gamma-s)<8\gamma\). As \(e^{17.78}<750^3/8\), it follows that \(3\log\gamma>3\cdot17.78\), and (1) yields
\[
 m>\frac{(3\cdot17.78-.001)\,750}{3.005}>13300=m_0.
\]

All terminating decimals used below are exact:
\[
 \rho=12.9,\quad L=6,\quad \mu=.515,\quad c_0=7.906,\quad r_0=6.625,\quad
 s_0=.114555,\quad g=.1689,
\]
\[
 K=\lceil mx/c_0\rceil,\quad N=KL,\quad R=\lceil r_0x\rceil,\quad
 S_2=\lceil s_0 m\rceil,\quad S=S_2+L-1,\quad
 r_+=r_0+1/x_0,\quad s_+=s_0+L/m_0 .
\]
In particular \(S<m\), \(R<r_+x<7x\), \(K>11100\), \(N<mx\), and
\[
 (K-1)L < RS_2,\qquad RS/N<Q_0:=r_+s_+c_0/L<(6g)^2,\qquad Q_0>1.
\]
The first inequality uses \(r_0s_0>L/c_0\). Hence the existing binomial-basis/Vandermonde translation argument selects \(N\) *distinct* columns of the \(R\)-by-\(S\) array on which the square minor \(\Delta\) is nonzero. Rows are indexed by \((k_a,l_a)\) over the complete \(K\)-by-\(L\) rectangle. Columns are \((r_j,w_j)\), entries
\[
 \binom{r_j m+w_j}{k_a}\alpha_1^{l_a r_j}\alpha_2^{l_a w_j}.
\]
Since the selected minor is algebraic, the same column locations give its three nonzero conjugate values. Define
\[
 \tau_a=l_a-(L-1)/2,\quad G_1=gLNR/2,\quad G_2=gLNS/2,\quad
 M_1=(L-1)\sum_jr_j/2,\quad M_2=(L-1)\sum_jw_j/2.
\]
The previous centered Cauchy inequalities apply: \(\left|\sum_a\tau_a r_{\pi(a)}\right|<G_1\), \(\left|\sum_a\tau_a w_{\pi(a)}\right|<G_2\), and \(\sum_a\tau_a=0\). The exact denominator argument (equivalently, the common-denominator cubic norm argument) gives
\[
  |\operatorname{Norm}(\Delta)|\ge q^{-4G_2}. \tag{2}
\]
Specifically the width \(D\) of the integer \(\alpha_2\) exponents across all permutations is less than \(2G_2\), and \(q^{2D}\prod_i\Delta_i\) is a nonzero integer.

## 2. A sharper polynomial factor from the actual column population

Let \(W=(R-1)m+(S-1)>0\), \(z_j=(r_jm+w_j-W/2)/m\), and
\[
 P=(K-1)N/2=\sum_a k_a,\qquad
 b=(W/2)\left(\prod_{k=1}^{K-1}k!\right)^{-2/(K(K-1))}.
\]
For every column permutation \(\pi\) we prove the uniform strict improvement, with \(j\) ranging over the selected columns:
\[
 \prod_a \frac{|m z_{\pi(a)}|^{k_a}}{k_a!}
 \ <\ b^P e^{-.315P}. \tag{3}
\]
If some zero \(z_j\) is assigned a positive exponent the product is zero and there is nothing to prove, and a zero exponent contributes 1 in all cases. Set \(v_j=2|m z_j|/W\in[0,1]\).

For \(y\in[0,1]\), count positions in the full rectangle for which \(v_j>y\). For a fixed \(w\), the left-tail values of \(r\) satisfy \(r< (1-y)W/(2m)-w/m\). Write \(r'=R-1-r\) on the right tail. Then \(r'<(1-y)W/(2m)-(S-1-w)/m\). In each tail at most the nonnegative part of the upper endpoint plus 1 integer \(r\) is possible. The sum of those two nonnegative parts is at most \((1-y)W/m\), and \(W/m<R\) because \(S<m\). Thus there are at most \(S((1-y)R+2)\) positions in both tails together. In an arbitrary selected \(N\)-column minor, if \(n_y\) is the number of selected columns of \(v_j\le y\), then
\[
 \frac{n_y}{N}\ge 1-\frac{RS}{N}(1-y)-\frac{2S}{N}
 \ >\ y-.08,
\]
where \(Q_0-1+2s_+c_0/(Lx_0)<.08\) and \(Q_0>1\).

Among any \(n\) rows the minimum possible sum of their exponents \(k_a\) is attained by taking the lowest \(n\) from the complete multiset of \(L\) copies of \(0,\ldots,K-1\). If \(n=Lh+e\), \(0\le e<L\), this minimum is \(Lh(h-1)/2+he\), at least \((n^2/L-n)/2\), because the exact difference is \(e(1-e/L)/2\ge0\). Consequently, with \(v=n/N\), the sum of the attached \(k_a\)'s divided by \(P\) is at least \((Kv^2-v)/(K-1)\ge v^2-1/(4(K-1))\).

If all factors with positive exponent have \(v_j>0\), apply \(-\log v_j=\int_{v_j}^1du/u\) and ignore the rows of exponent zero. On each subinterval \([h/20,(h+1)/20]\) for \(h=2,\ldots,19\), every row assigned a column with \(v_j\le h/20\) contributes throughout that interval. Its integral has width times minimum density \(1/(h+1)\), and the corresponding exponent mass is at least
\[
 P\left[(h/20-.08)^2-.00003\right]
\]
because \(K>11100\). Hence
\[
 \frac1P\sum_{a:k_a>0}k_a(-\log v_{\pi(a)})
 \ \ge\ \sum_{h=2}^{19}\frac{(h/20-.08)^2-.00003}{h+1}
 =\frac{70699958039}{221707200000}>.315 .
\]
This proves (3): \(\prod_a k_a!=(\prod_{k=1}^{K-1}k!)^L\), so the unweighted normalization is \(b^P\).

## 3. Bivariate simultaneous coefficient bound

Fix an embedding and abbreviate \(\ell=\ell_i,\lambda=\lambda_i\). Replacing \(\binom{X}{k}\) within each fixed \(l\) block by \((X-W/2)^k/k!\) is a unit-triangular row operation. Factoring the column centers and using \(\sum_a\tau_a=0\) gives
\[
 \Delta_i=e^{M_1(m\ell-\lambda)+M_2\ell}\, F_i(1,1),\qquad
 F_i(Z,Y)=\det_{a,j}\left[\frac{(m Z z_j)^{k_a}}{k_a!}
           e^{Z\tau_a m\ell z_j-Y\tau_a r_j\lambda}\right]. \tag{4}
\]
This is an entire series in both variables. In the Cauchy product across rows, the coefficient row for a pair \((d,c)\) is zero if \(d<k_a\); otherwise it is a scalar depending only on \(a,d,c\), times the row \((z_j^d r_j^c)_j\). Explicitly the scalar is
\[
 \frac{m^{k_a}}{k_a!}
 \frac{(\tau_a m\ell)^{d-k_a}}{(d-k_a)!}
 \frac{(-\tau_a\lambda)^c}{c!}.
\]
Thus any nonzero determinant term has \(N\) **distinct** pairs \((d,c)\) of nonnegative integers: even if two distinct scalar multipliers occur for the same pair, the corresponding rows are proportional. The coefficient at a fixed total pair \((D,C)\) is a finite sum of these terms with \(\sum d=D,\sum c=C\), so it can be nonzero only if some such distinct tuple exists. All rearrangements are legitimate either as finite coefficient identities or as absolutely convergent exponential power series.

For this tuple write \(h_c=\#\{\text{rows with second degree }c\}\), so \(\sum h_c=N\). The distinct first degrees at each \(c\) contribute at least \(h_c(h_c-1)/2\). Set \(u=(1+\mu)N/2\) and \(v=(1-\mu)N/2\) (these are not the root and the relative column moduli above). Completing the squares gives
\[
 h_0^2/2\ge uh_0-u^2/2,\quad
 h_1^2/2+\mu N h_1\ge uh_1-v^2/2 .
\]
For \(c\ge2\), \(h_c^2/2+\mu Nc\,h_c\ge uh_c\) since \(\mu\ge1/3\). Therefore, with \(\sigma=1-(1-\mu)^2/2=70591/80000\), every nonzero coefficient of \(F_i\) has
\[
 D+\mu NC\ \ge\ uN-(u^2+v^2)/2-N/2=(\sigma N^2-N)/2=:H. \tag{5}
\]

Now set the two radii \(\rho\) and \(Y_0=\rho^{\mu N}\). For each permutation term in (4), combine the exponentials first into the two single exponentials, with signed aggregate coefficients \(m\ell\sum_a\tau_a z_{\pi(a)}\) and \(-\lambda\sum_a\tau_a r_{\pi(a)}\). This ordering is crucial: we do not separately absolute-value the exponent coefficients in each row. The centered bounds imply
\[
  |m\ell\sum_a\tau_a z_{\pi(a)}|\le|\ell|(mG_1+G_2),\quad
  |\lambda\sum_a\tau_a r_{\pi(a)}|\le|\lambda|G_1.
\]
In the first inequality use \(\sum\tau_a=0\). By (3) and triangle inequality on the coefficients, the absolute coefficient sum of \(F_i\) at these radii is at most
\[
 N!(\rho b)^P \exp(-.315P+\rho|\ell|(mG_1+G_2)+Y_0|\lambda|G_1).
\]
By (5), evaluating at \((1,1)\) loses at least a factor \(\rho^{-H}\) relative to this upper bound: each nonzero coefficient of bidegree \((D,C)\) carries radius weight \(\rho^{D+\mu NC}\ge \rho^H\).

The scaled error term is uniformly \(Y_0|\lambda|G_1<1\), also when \(x,m\) have no upper bounds. Indeed \(5G_1<20mx^2\) from \(N<mx\), \(R<7x\), and \(5gL\cdot7/2<20\). Put \(a=\mu L\log\rho<7.902=a_+\). Then \(1-a_+/c_0>6.7/m_0\), and the scale has log
\[
 \log Y_0=\mu N\log\rho\le a\,mx/c_0+a .
\]
The upper log of \(Y_0\cdot5t^{1-m}G_1\) is below
\[
 a_++3+(1-(6.7/m_0)m)x+\log m+2\log x .
\]
Here \(\log20<3\). Since \(\log u/u\) decreases on \(u>e\), \(\log m\le(m/m_0)\log m_0<1.52x(m/m_0)\), using \(\log m_0<10<1.52x_0\). Also \(2\log x<x\) for \(x\ge x_0\), by checking \(x_0<e^2\), \(x_0>4\) and monotonicity of \(x-2\log x\). Thus the displayed expression is at most \(a_++3+(2-6.7+1.52)x_0<0\). This proves the bounded error claim.

## 4. Compare with the norm and conclude

Use \(N!\le N^N\) in the last estimate. Multiplying the bounds for the three fixed conjugates in (4) cancels the centers, because \(\alpha_1,\alpha_2\) have norm 1. Let \(\bar\ell=\sum_i|\ell_i|/3\). Combining the result with (2), taking logarithms and dividing by \(3N/2\) gives
\[
 K(\sigma L-1)\log\rho
 \le2\log N+2/N+(K-1)(\log b-.315)
      +g L\big[\rho\bar\ell\,(Rm+S)+4Sx\big]. \tag{6}
\]
For clarity, \(2(H-P)/N=\sigma N-K=K(\sigma L-1)\); the finite denominator contributes \(8G_2\log q/(3N)=4gLSx\). This uses the same algebraic minor across all three estimates.

Divide (6) by \(K\ge mx/c_0\). The elementary factorial integral bound already used in the direct proof yields
\[
 \frac{2}{K(K-1)}\log\prod_{k=1}^{K-1} k! >
 \log K-1.5-(\log K+.5)/K > \log K-1.501,
\]
because \(K>11100\) and \(\log 11100<9.4\). Further \(W/(2K)<(c_0/2)(r_0+s_+/x_0)\), which is less than \(e^{4.77-1.501}\). This proves \(\log b<4.77\). The two small terms after division sum to less than .0021 by monotonicity of \(\log(6K)/K\), \(\log(6\cdot11100)<11.2\), and \(2/(NK)\le 2/(6\cdot11100^2)\). By (1) and \(R<r_+x,S<s_+m\), the last summand after division is strictly below
\[
 g L c_0\left[r_+\rho\frac{3.005}{750}
             +s_+\left(4+\frac{\rho\,3.005}{750x_0}\right)\right]<6.5 .
\]
Thus the right is less than \(.0021+4.77-.315+6.5=10.9571\).
On the other hand \(e^{2.557}<\rho\), and the left exceeds \((\sigma L-1)\cdot2.557=10.980589025\), a contradiction.

This proves \(q<421875000\) prior to any finite computation. The new method replaces the one-variable good/bad split by genuine bivariate coefficient vanishing and uses the distribution of the very same selected columns to improve the polynomial factor. The two exact arithmetic replay scripts check all rational comparisons and exponential endpoints independently. The earlier dual finite replay still supplies the covering range; the existing registered bridge and known odd result are unchanged. There is no full Lean or official claim.
