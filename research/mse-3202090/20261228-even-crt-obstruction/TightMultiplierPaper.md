# Coefficient cancellation sharpens the even-exponent census

2026-12-28. Continuation of MultiplierPaper.md for mse-3202090.R1.H2.R3.H1. Paper/exact computation, not full H1 and not an official validation.

For m=3h+2 even, define F_m=(m+1)R_m+R_(m+1), as in the companion note. Fix row j and X-index i. Let r=m−3i−j. For j=1 or 2 the signed coefficient in R_m is (−1)^(m−j) times sum_a binom(m,r−2a) B_a, with B_a=binom(i+a,a). For j=0 and i≥1 the identical formula uses B_a=binom(i+a−1,a) because the last reduction to degree zero must be a decrement by three. For j=0 and i=0 the coefficient of R_n is simply (−1)^n (only the constant binomial term can reach degree zero without a decrement of three).

After extracting sign (−1)^(m−j), the combined coefficient for r≥0 is the sum of

    [(m+1) binom(m,r−2a) − binom(m+1,r+1−2a)] B_a

over a≤floor(r/2), with an additional term −B_((r+1)/2) if r is odd. For s=r−2a≥0 the displayed bracket is (m+1) binom(m,s) s/(s+1)≥0. If r is odd, put k=(r−1)/2. The contribution of a=k is (m+1)m/2 × B_k. Meanwhile B_(k+1)/B_k is (i+k+1)/(k+1) for j=1,2, or (i+k)/(k+1) for j=0,i≥1. Both are at most m since m=3i+j+2k+1. Thus the extra negative term does not spoil the row sign for m≥14. At (j,i)=(0,0) the coefficient is m>0 directly.

Only coefficients with r=−1 come exclusively from R_(m+1) and have the opposite sign. For m=3h+2, the only such coefficient is row j=0 at i=h+1; it equals −1 (all decrements by three). Therefore for fixed X=Q>0 the exact absolute-coefficient sum in the B row is F_B(Q)+2Q^(h+1), that in A is −F_A(Q), and that in C is F_C(Q). The X^h Y² coefficient is zero; remove its next leading contribution cQ^(h−1) from the C row when comparing all lower terms at T=Q^(1/3). The existing weighted ratio and size conditions remain unchanged.

At T=1000, exact replay up to m=10000 yields every m=14,20,…,4442 in class 2 mod 6 (739 in this class), and every m=16,22,…,3724 in class 4 mod 6 (619). Total 1,358 fixed even exponents; exactly 57 more than the earlier 1,301. This does not prove failures after the cutoff are genuine solutions or remove all even exponents. Combined with the earlier verified all-exponent q≤10^9 prime-base sweep, these fixed m values are excluded for every prime base q.

TightMultiplier.py used the paired matrix scalar recursion and exact row signs, EXIT0 in 55.433 s wall, flag SHA-256 70ce0cf9a7eeef82fbcaf2a9204121d4b3db0440870149f916b2cf333447bcbe. TightIndependent.py separately verified each of the 57 new exponents 4106,4112,…,4442, using matrix sixth power, exact near-leading combined C coefficients, and triangle bounds for all other monomials; that replay does not use any combined-row sign assumption. EXIT0 in 1.553 s wall, independent witness SHA-256 7f695d5f54eeff78f83967357149df6226534c67e7cdf3e9cb9d73f9bd3deee6.
