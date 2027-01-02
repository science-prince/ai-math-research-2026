# Reducing the complete cubic proof to the portable first-billion replay

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. This strengthens the direct simultaneous determinant: every hypothetical even cubic solution satisfying the stated prime hypotheses, m>=14, and even m must have q<10^9. The old exact residue proof through 10^9 is then sufficient for every admissible even exponent. All higher sweeps are unnecessary for mathematical closure or for a full independent rerun of the computational part.

This is the same registered cubic leaf as in the complete proof index, not the noncubic sibling or the larger original problem. There is no official Lean submission or stock checker claim.

## 1. Domain and explicit bounds

Use exactly the direct proof's field, unit and three branches constructed in its section 1, now assuming t=q^(1/3)>=1000. Make the following changes to its starting numerical bounds. Set x=log t and x_0=6.9<x. We still have

    |ell_i| < 3.004/t,    |lambda_i| < 5 t^(1-m),    |ell_real| > 1/t.

For the first bound, w=1/|beta_i|<1.000002/t<1/999, and 3*1.000002/(1-1/999)<3.004. The other two inequalities follow exactly as at t>=6000: u+1<2t, u<2t, and 3u/(p-u)<4t^(1-m), while 0<log(p^3/q^m)<t^(1-m). In particular U is nontrivial since m/t>5t^(1-m). Let gamma be U or its inverse with real value >1. The same residue P_0 and norm proof gives q<=N(gamma-s)<8 gamma, so log gamma>18.64 from exp(18.64)<125000000<=q/8. Since |m ell_real-lambda_real|=3 log gamma, we get

    m > (3*18.64-.001)*1000/3.004 > 18600 = m_0.

There is still no prior upper bound on t or m, no fundamental-unit hypothesis, and no field logarithm theorem.

## 2. Parameters, same minor and arithmetic estimates

All terminating decimals are exact rationals. Put

    rho=13.1, L=6, mu=.836, sigma_0=2 mu-mu^2=.973104,
    c=12.92, r=6.03, s_0=.07703, g=.1691,
    K_0=ceil(m x/c), N=L K_0,
    R=ceil(r x), S_2=ceil(s_0 m), S=S_2+L-1.

Here s_0 is a width parameter, not the sign of p modulo q. The rank proof from the direct argument applies without changes: S_2-1<s_0 m<m, the grid coordinates r_index m+w are injective, and R S_2>=r s_0 m x>(L/c)m x>(K_0-1)L. The first strict rational inequality uses r s_0=.4644909>L/c. The original Vandermonde translation argument thus selects one nonzero minor, to be reused at every conjugate.

Put r_+=r+1/x_0 and s_+=s_0+L/m_0. We have R<r_+ x and S<s_+ m, hence R S/N<r_+ s_+ c/L<(6g)^2. This is the exact condition for the Cauchy-Schwarz centered bounds G_1=g L N R/2 and G_2=g L N S/2. The finite valuation calculation is identical, with

    |N_(K/Q)(Delta)| >= q^(-4G_2).

Taking K_0>9900, the elementary factorial integral still gives the lower enclosure log K_0-1.501, since (log K_0+.5)/K_0<.001. Consequently log b<5.17: bound W/(2K_0)<(c/2)(r+s_+/x_0) and compare to exp(5.17-1.501). The term 2 log(2N)/K_0 is below .0025 since N=6K_0 and log(12*9900)<12.

## 3. Changed row-error envelope and vanishing order

Use the exact centered determinant expression of the direct proof at each embedding, using the three chosen logs. Now take

    E_0 = 300 x t^(1-m).

The centered error is |tau_a r_j lambda_i|<93x t^(1-m)<1; indeed (L/2) r_+*5<93, x<t and m>=14. Thus |exp(-tau_a r_j lambda_i)-1|<E_0 using e<3. Also E_0<rho^(-mu N): we have log E_0<6+log x+(1-m)x<(3-m)x. Put a=mu L log rho<12.905. Since N=L ceil(m x/c),

    mu N log rho <= a m x/c+a < (12.905/c)m x+12.905 < (m-3)x,

the last inequality following from [m_0(1-12.905/c)-3]x_0>12.905.

Expand the determinant in no-error and error rows as in the direct argument. If h rows have no error factor, the scale-variable determinant vanishes to order at least h(h-1)/2, and the other N-h rows give a factor E_0^(N-h). The combined exponent is bounded for every integer 0<=h<=N as follows:

    mu N(N-h)+h(h-1)/2
       = (h-mu N)^2/2 + ((2mu-mu^2)N^2)/2 - h/2
       >= (sigma_0 N^2-N)/2.

This uses only -h/2>=-N/2, so neither rounding the stationary point nor the endpoint values causes an exception. Therefore replace the rho exponent -N(N-1)/2 in the direct paper's (4) by -(sigma_0 N^2-N)/2. All other factors are unchanged: 2^N N! <= (2N)^N, the polynomial factor is (rho b)^((K_0-1)N/2), the centered exponent for the absolute value is rho |ell_i|(m G_1+G_2), and the analytic center powers cancel in the product over all three embeddings. Comparing with the same rational norm bound and dividing by 3N/2 yields

    K_0(sigma_0 L-1)log rho <= 2log(2N)+(K_0-1)log b
       +g L [R rho m ell_bar + S(rho ell_bar+4x)].

This is an elementary row expansion with a different error allowance; it does not use an external linear-form theorem.

## 4. Exact numerical contradiction and shorter complete replay

Divide by K_0>=m x/c. Uniformly t>=1000, the right hand side is strictly below

    .0025+5.17+g L c [
        r_+ rho * 3.004/1000
        + s_+ *(4+rho *3.004/(1000*x_0))
    ]
    < 12.419604.

The left side is strictly above (sigma_0 L-1)*2.572=12.444940928, since exp(2.572)<13.1. Both rational bounds, all log comparisons, and the exact integer cube endpoint are certified in the independent short arithmetic scripts.

Consequently t<1000 and q<1000000000. An admissible even m belongs to 2 or 4 modulo 6, and q must be 1 modulo 24 by the elementary mod-8 and mod-3 conditions in the direct proof. The [portable first-billion dual certificate](../20261230-low-base-dual-portability/README.md) alone covers all these q from 25 to 1000000001 exclusive, with no upper cutoff on m. It reports 42 matched blocks, 6354932 prime bases, zero surviving exponent classes, both actual engines exit 0, and wall time 23.553 seconds on the recorded host. The complete mathematical branch closes with that one interval instead of the much larger continuous scans. For the exact registered H1, use the same existing local_test bridge and the previously merged oddExp as in the complete certificate index.

No finite proof was executed in Lean for this result; the complete mathematical proof retains its paper-plus-exact-computation status.
