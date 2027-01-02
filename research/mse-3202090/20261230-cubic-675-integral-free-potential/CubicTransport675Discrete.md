# Integral-free row potential and capacity bridge for T=675

This is an alternate, weaker numerical route for the same analytic cutoff
q < 307546875 in the exact cubic leaf. It does not improve that cutoff, make a
new finite search, or assert a new Lean verification. It removes the supremum,
convex-function integration, and Riemann-sum argument from the row-potential
comparison; all discrete averaging is an exact integer table of 20 residues.

## 1. Direct row band majorant

In [JointTransport675, §2](../20261230-joint-transport-675/JointTransport675.md) (source SHA-256 `8dda99c93747cba8ea26a273bc0a198ea509682d6f4c7645472cbfbbbcfd8416`), the penalty for k/K = d and an assigned normalized
column magnitude v is
\[
 f_\tau(d,v)=2d\log v+A\tau v-C_2v^2,\quad A=3.018,\quad C_2=5.58,
\]
where \(\tau\) ranges over \(1/2,3/2,5/2\), each with multiplicity two in
the complete set of rows. Take the paper's same 11 test points \(d=j/10\)
and integer bounds \(B_{\tau,j}\) with denominator \(10^6\). For each
positive \(v\le1\), these bounds hold directly for \(f_\tau\) and not just
for a set of sampled v: the tangent inequality at the rational \(v_0\)
and completion of the square give
\[
 f_\tau(d,v)\le
 2d(\log v_0-1)+(A\tau+2d/v_0)^2/(4C_2)<B_{\tau,j}/10^6
 \quad(d=j/10).
\]
The new replay independently recovers these inequalities using the upper
bound on \(\log v_0=-2\operatorname{atanh}((1-v_0)/(1+v_0))\) obtained by
retaining 42 positive terms before reversing the sign, plus exact
integer/rational inequalities. At \(v=0\), a row with \(k>0\) makes that
permutation's entire original product vanish. For \(k=0,v=0\), set its
penalty to zero; the bounds \(B_{\tau,0}>0\) still apply.

For an actual degree \(0\le k<K\) put \(i=\lfloor20k/K\rfloor\). Then
\(0\le i<20\). For fixed positive \(v\le1\), \(f_\tau(d,v)\) is affine
and nonincreasing in d, because its slope is \(2\log v\le0\).
Consequently we need only the left endpoint \(i/20\), for the same
actual assigned column. Writing \(H_{\tau,i}\) with denominator \(2\cdot10^6\),
take \(H_{\tau,2j}=2B_{\tau,j}\) and
\(H_{\tau,2j+1}=B_{\tau,j}+B_{\tau,j+1}\). The first rule is the original
pointwise bound; the second is the exact arithmetic mean of the two
pointwise bounds at the adjacent tenths, since \(f_\tau(\cdot,v)\) is affine.
No operation on a supremum and no integral is used.

## 2. Exact discrete averages on all K > 10370

Let \(c_i(K)\) count degrees \(k\in\{0,\dots,K-1\}\) in band i. This is
the number of integers in the half-open interval
\([\lceil iK/20\rceil,\lceil(i+1)K/20\rceil)\). Both endpoints are in
\([0,K]\), and the left/right comparisons are precisely
\(iK\le20k<(i+1)K\); hence
\[
 c_i(K)=\lceil(i+1)K/20\rceil-\lceil iK/20\rceil.
\]
Define \(W_i=\sum_\tau (H_{\tau,i}+4200000)\) and \(C=\sum_i W_i=311120593\).
If \(K=20a+r,\ 0\le r<20\), the integer numerator for the shifted
row bound is
\[
 \sum_i W_ic_i(K)=aC+E_r=(KC+D_r)/20,
\quad E_r=\sum_iW_i c_i(r),\quad D_r=20E_r-rC.
\]
These formulas also hold for \(r=0\), with every \(c_i(0)=0\) by the
ceiling-difference definition, so no division by r occurs. The 20 integer
values \(D_r\) are listed by the replay; their maximum is \(83707087\),
attained at \(r=1\). Each \(\tau\) occurs twice, cancelling the two in
\(N=6K\) when averaging. After removing the \(2.1\) shift, the bound is
\[
 \frac1N\sum_a f_{|\tau_a|}(k_a/K,v_{\pi(a)})
 \le \frac{C+D_r/K-252000000}{120000000}
 \le \frac{C+83707087/10371-252000000}{120000000}<.49275 .
\]
The last gap is \(55411640000/4978080000000000>0\). The entire sum has
accounted for exactly the rows of the determinant, independently of the
particular permutation \(\pi\) and without changing its columns. The
[previous selected-column moment](../20261230-cubic-675-selected-column-moment/README.md),
with the capacity from §3 below and the ordered-field normalization in
JointTransport675, gives a column contribution \(<2.002\). Thus the
normalized transport penalty is less than \(2.49475\), rather than the
sharper old \(2.465\); this still gives
\[
 \text{RHS}<.0022+4.77+3.692+.49275+2.002
             =10.95895<10.980589025<\text{LHS},
\]
using the other previously verified paper estimates without changes.

## 3. Direct scaled inequalities for the capacity input

Let \(m>12600,\ x>3257/500=6.514\), \(N=6K\), and take the exact same
ceiling parameters as in [JointTransport675, §1](../20261230-joint-transport-675/JointTransport675.md):
\(K=\lceil1000mx/7909\rceil\), \(R=\lceil53x/8\rceil\),
\(S_2=\lceil573m/5000\rceil\), and \(S=S_2+5\). The scaled ceiling
inequalities give
\[
 7909K\ge1000mx,\quad
 8R\ge53x,\quad 8(R-1)<53x,\quad
 5000(S-6)<573m.
\]
Thus \(7909K>2\cdot12600\cdot3257>7909\cdot10370\), and
\(8R>53\cdot3257/500>8\cdot43\), so \(K>10370\) and \(R\ge44\).
Moreover, since \(154(3257/500)>1000\) and \(48\cdot12600>600000\),
\[
 1000R<6625x+1000<6779x,\qquad
 100000S<11460m+600000<11508m.
\]
Together with \(S=S_2+5\) and \(S_2\ge0\) these imply
\(1\le S<m\). Multiply the positive upper bounds for R and S and insert
\(1000mx\le7909K\). This gives
\[
 10000RS<
 \frac{10000\cdot6779\cdot11508\cdot7909}{1000\cdot100000\cdot1000}K
 <10284N.
\]
The second comparison is an integer cross-multiplication, with positive
difference \(373026120000\). This supplies precisely the weaker
capacity required by the archived division-free integer moment. It avoids
a product of several real reciprocals for this ancillary bound.
No claim is made here for the other geometric/rank inequalities, which
retain the prior paper proof.

## Reproduction and status

Run `node CubicTransport675DiscreteVerify.js`. The source rechecks the 33
tangent inequalities, all 20 exact residuals, the terminal strict margin,
the capacity cross-comparison, and direct row counts on 66 representative
K with 726,822 input degrees. The sampled direct counts are regression
checks; the interval and residue formulas above justify the unbounded
range. The Lean work in progress is separate. No new kernel interval
coverage or official proof validation follows from this alternate route.
