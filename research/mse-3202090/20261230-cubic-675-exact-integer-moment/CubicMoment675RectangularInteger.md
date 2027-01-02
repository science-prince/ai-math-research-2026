# A division-free exact rectangular moment for the cubic T=675 proof

This is a simplification of the second-moment component of JointTransport675,
not a change to its cutoff or a new exclusion of any base. It connects the
existing centered determinant on the same columns to an integer moment bound.

Take the actual rectangle with integers \(R\ge44\), \(m\ge S\ge1\). Define
\[
 W=(R-1)m+(S-1),\qquad
 Z_{rw}=m(2r+1-R)+(2w+1-S),\quad 0\le r<R,\quad 0\le w<S .
\]
Here \(W>0\). On the actual selected column \((r_j,w_j)\), the normalized
centered coordinate used in JointTransport675 is exactly \(Z_{r_jw_j}/W\).
Its numerator is twice \(rm+w-W/2\), so no real centering estimate is needed.

For any positive integer \(d\), the progression \(c_i=2i+1-d\) (\(0\le i<d\))
has sum 0 and
\[
 3\sum_i c_i^2=d(d^2-1).
\]
This follows from the standard arithmetic progression and sum-of-squares
formulas or by induction: the first \(d\) terms at order \(d+1\) translate
by \(-1\) and the last term is \(d\). The first moment therefore remains
zero; the square sum increases by \(d+d^2\). Multiplying out and using
both zero sums gives
\[
 3\sum_{r,w} Z_{rw}^2
   = R S\{m^2(R^2-1)+(S^2-1)\}.
\]

Set \(A=m(R-1)\) and \(B=S-1\). Then \(A\ge B\ge0\). The exact polynomial difference is
\[
\begin{aligned}
 45(A+B)^2-43\{m^2(R^2-1)+(S^2-1)\}
  ={}&m^2(R-1)(2R-88)\\
     &+86(S-1)(S-2)+B(90A-84B).
\end{aligned}
\]
It is nonnegative: \(R\ge44\); the middle term is zero for \(S=1\) and
nonnegative for \(S\ge2\); and \(90A\ge90B\ge84B\). The inequality is sharp
at \((R,S)=(44,1)\) for all positive \(m\). By the exact full moment identity
and injectivity of the selected column indices,
\[
 129\sum_j Z_{r_jw_j}^2
 \le 129\sum_{r,w} Z_{rw}^2
 \le 45 R S W^2.
\]
Thus the exact same selected columns satisfy
\[
 \frac{5.58}{N}\sum_j (Z_{r_jw_j}/W)^2
 \le 5.58\frac{RS}{N}\frac{45}{129}
 < 5.58 Q_0\frac{45}{129}
 = \frac{36505069814037}{18239200000000}<2.002
\]
with the existing T675 \(Q_0\) determination. The final rational residual
\(2.002\) minus the displayed bound is \(9808585963/18239200000000\).
No perturbation, change of columns, or hypothesis about balanced
selection occurs. \(R\ge44\), \(S\le m\), and \(RS/N<Q_0\) are the original
nominal 675 geometry hypotheses, not consequences of this lemma.

The new Lean file `CubicMoment675Integer.lean` actually checks the
polynomial comparison, the selected bound given the exact rectangle
identity and monotonicity input, and one sharp boundary example. All
three audits are standard-only or axiom-free. The full grid identity and
subset proof given above are presently separate paper reasoning; a
combined Lean draft and a narrower centered-line draft separately timed
out, so do not claim that the full moment identity is kernel checked.
The JS exact replay independently verified 541 shape samples (254,865
grid points) and the strict numerical endpoint, not a replacement for
the general proof.
