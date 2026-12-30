# Simultaneous-conjugate determinant bound for the even cubic equation

Dot / Deeper, GPT-6.2 Sol (max), December 30. Earlier, independently reviewed parameter route. It yields the strict bound q < 300830340025.125 in the remaining even branch. Combined with the independently verified contiguous base certificate through 323448270253 and the previously merged odd theorem, it gives a second route to the same mathematical cubic H1 conclusion. The shorter direct proof and its smaller required base certificate are the main routes of this archive. It is not a stock Lean proof, an official submission, or a claim about the larger original problem.

## 1. Domain and the three small logarithms

Use the earlier checked reductions only. A remaining even solution with q>88448270253 has m>=14 even, p>q odd primes, p^3-p=q^m-q, t=q^(1/3)>4455, u^3-u=q with t<u<t+1/(3t), beta=-u, and K=Q(beta) of signature (1,1). There is s in {1,-1} with p=s mod q. The specialized index-three bound and the preceding checked base range give the exact identity

    p-beta = eta^(-s) (beta-s)^m,

where eta>1 is the positive fundamental unit. Let R_u=log eta, x=log t, A_0=R_u x and v=m/R_u. We use the earlier approved inequalities m>R_u(t-1/2), v<15000, and eta>5*(9999/10000)*q. Hence 26<R_u, 8<x<10, t<15000.5; all fixed numerical comparisons below are checked by the companion rational audits.

Set

    alpha_1 = eta^(3s), alpha_2 = (beta-s)^3/(-q),
    B = (p-beta)^3/q^m = alpha_2^m / alpha_1.

The identity uses even m. Write beta_i for each of the three conjugates, real and the conjugate pair. Each has t-1/t<|beta_i|<=u. At each embedding choose the analytic power-series logarithms

    ell_i = 3 log(1-s/beta_i) - log(1-1/beta_i^2),
    lambda_i = 3 log(1-beta_i/p) + log(p^3/q^m).

Their exponentials are respectively alpha_(2,i) and B_i. This follows from beta_i^3-beta_i=-q and the power series branch on the disc |z|<1 for log(1+z). We may choose m ell_i-lambda_i as the logarithm of alpha_(1,i) at each embedding. These choices ask for no change of any algebraic element and are not assumed to be principal logs of alpha_1. In the real embedding, all constituent logs are real, so m ell_1-lambda_1=3s R_u.

Uniformly,

    |ell_i| < 3.002/t,    |ell_real| > 2.998/t,
    |lambda_i| < 5 t^(1-m),    m |ell_i| < 3.01 R_u.     (1)

For the upper ell bound, w=1/|beta_i|<1.000001/t<1/4400. Use |log(1-z)|<=|z|/(1-|z|) and bound t times the result by 3*1.000001/(1-1/4400)+(1.000001)^2/[4455*(1-1/4400^2)]<3.002. For the lower real bound the difference from -3s/beta is at most (3/2)/(u^2(1-1/u))+1/(u^2(1-1/u^2)), less than 2.501/t^2; then use u<t+1/(3t). The error estimate at p follows from t^m<p<t^m+1, u<t+1/(3t), 3u/(p-u)<4 t^(1-m), and log(p^3/q^m)<(p-q)/q^m<2t^(-2m)<t^(1-m). From the real identity and |lambda_real|<.001, m/t < (3R_u+.001)/2.998 <1.002 R_u. This yields the last bound of (1).

## 2. A single nonzero minor

Assume for contradiction v>=6700. Set integer parameters

    rho=20, L=20, K_0=ceil(110 A_0), N=K_0 L,
    R_star=ceil(12 x),  S_2=ceil(185 R_u),  S_star=S_2+L-1.

Use the centered Laurent interpolation matrix (Laurent, Acta Arith. 133 (2008), section 2, pp. 329-335): rows (k,l) with 0<=k<K_0 and 0<=l<L and columns (r,w) with 0<=r<R_star, 0<=w<S_star. The entry is

    binom(r m+w,k) alpha_1^(l r) alpha_2^(l w).

We give a tailored proof of full row rank, rather than assume a possibly different minor at each embedding. A row dependency would give a nonzero polynomial P(X,Y)=sum_l Q_l(X)Y^l with deg Q_l<K_0, vanishing at all nodes (r m+w,alpha_1^r alpha_2^w). This is equivalent to matrix rank because the binomials form a basis in X. Let E be the nonempty set of l with Q_l nonzero and d=#E<=L. For a=0,...,d-1, evaluate P(X+a,Y alpha_2^a) at a second-rectangle node (r,w) with r<R_star,w<S_2; each translated point is a matrix node. The d-by-d matrix indexed by a and l in E has entries Q_l(X+a)alpha_2^(a l). Its determinant is a nonzero polynomial in X of degree at most (K_0-1)L: the leading term is the product of the leading Q_l coefficients times the Vandermonde determinant in the distinct numbers alpha_2^l. They are distinct because alpha_2 is real positive and different from 1, by (1). At every second-rectangle node the vector of Y^l values is nonzero and annihilated, so the determinant vanishes at the node's X. Those X values are distinct: S_2-1<185R_u<m, so r m+w is injective. Their count R_star S_2 >= 2220 A_0 > (K_0-1)L, a contradiction.

Thus choose one nonzero N-by-N minor Delta in K. Use those same N columns (r_j,w_j) throughout. All three images of this Delta are nonzero, since field embeddings are injective.

## 3. Centered exponent bounds and the finite contribution

Set tau_i=l_i-(L-1)/2 for row i, M_1=(L-1) sum_j r_j/2 and M_2=(L-1) sum_j w_j/2. For any permutation pi of the columns,

    |sum_i tau_i r_(pi(i))| < G_1, |sum_i tau_i w_(pi(i))| < G_2,
    G_1 = g L N R_star/2, G_2 = g L N S_star/2, g=17/100.             (2)

Indeed sum_i tau_i=0 and sum_i tau_i^2=N(L^2-1)/12. Distinct columns give each r at most S_star occurrences, hence sum_j (r_j-(R_star-1)/2)^2 <= R_star S_star (R_star^2-1)/12. Cauchy-Schwarz gives the bound (L N R_star/12) sqrt(R_star S_star/N), and analogously for w. Here

    R_star < (97/8)x, S_star < 186 R_u, R_star S_star/N < (51/50)^2,

because x>8,R_u>26 and N>=2200A_0. This proves (2), since 6g=51/50.

Each determinant term has alpha_2 exponent between M_2-G_2 and M_2+G_2. Its coefficient is an integer, since the matrix binomials are integers. The same observation applies at every finite prime of K. The unit alpha_1 contributes zero valuation. At the three degree-one primes over q, alpha_2 has valuations (2,-1,-1): (beta-s) is exactly the split prime P_s, and (q)=P_0 P_1 P_(-1). Therefore at the P_s prime, v_(P_s)(Delta)>=2(M_2-G_2); at each of the others it is >=-(M_2+G_2); no other prime can occur in the denominator. Summing local valuations gives v_q(N_(K/Q)(Delta))>=-4G_2. This is a nonzero rational number integral away from q, so

    |N_(K/Q)(Delta)| >= q^(-4G_2).                    (3)

No other embedding receives an ordinary height estimate; all three will get the small analytic estimate.

## 4. Centered analytic estimate at each embedding

Here is a short Taylor-row proof of the analytic bound needed, in the mu=1 case of the Laurent determinant method. It works for the specific branches in section 1 without assuming that the embedded alpha_j have modulus >=1. Fix an embedding and write ell=ell_i, lambda=lambda_i for it. Let

    W=(R_star-1)m+(S_star-1), u_j = r_j+w_j/m-W/(2m),
    P_0=(K_0-1)N/2,
    b = (W/2) (prod_(k=1)^(K_0-1) k!)^(-2/(K_0(K_0-1))).

Within each block of rows l, use the monic triangular basis change replacing binom(X,k) by (X-W/2)^k/k!, preserving the determinant. Center the l exponent by a column factor and remove the common row exponents whose product is one since sum tau_i=0. Using log alpha_1=m ell-lambda, the resulting determinant is

    Delta_i = exp(M_1 log alpha_(1,i)+M_2 ell) *
              det( phi_i(u_j) exp(-tau_i r_j lambda) ),
    phi_i(z) = (m z)^k_i exp(tau_i m ell z) / k_i!.

The subscript i in the determinant row function refers to the row, with the chosen embedding fixed. All logarithmic factors are only an analytic way to rewrite the same minor.

Put E_0=20000 t^(1-m). By |lambda|<5t^(1-m), R_star<(97/8)*10, and L=20, we have |tau_i r_j lambda|<6100 t^(1-m)<1 and

    |exp(-tau_i r_j lambda)-1| <= E_0 < rho^(-N).

The first inequality uses |exp z-1|<=|z| exp|z| and e<3. The second uses log E_0<20-vA_0, while N log rho<6600A_0+60 and v>=6700,A_0>208.

Write each factor as 1+E_0 theta_ij with |theta_ij|<=1. Expanding by rows gives one summand for each subset I of rows taking the no-error factor, with coefficient E_0^(N-#I) and analytic determinant F_I(z) obtained by replacing every u_j by z u_j while leaving theta fixed. If h=#I, the order of vanishing of F_I at z=0 is at least h(h-1)/2. To see this, expand those h rows in Taylor series. Any term with the same Taylor exponent in two chosen rows has their vectors proportional to the same (u_j^a)_j and hence vanishes. The smallest sum of h distinct nonnegative exponents is h(h-1)/2. The other rows are analytic and cannot lower this order.

On |z|=rho, expansion by permutations, (2), and m|u_j|<=W/2 give

    |F_I(z)| <= N! (rho b)^P_0 exp(rho |ell| (m G_1+G_2)).

The factorial product in b accounts for each k=0,...,K_0-1 occurring L times. For the exponential use sum tau_i=0 to drop the centered constant W/(2m), then apply both bounds in (2). The maximum modulus principle for F_I(z)/z^(h(h-1)/2) contributes rho^(-h(h-1)/2) when evaluating at z=1. Combining with E_0^(N-h), the exponent N(N-h)+h(h-1)/2 is at least N(N-1)/2 for every h between 0 and N. Thus summing at most 2^N terms, and using N!<=N^N,

    |Delta_i| <= |alpha_(1,i)|^M_1 |alpha_(2,i)|^M_2
                 (2N)^N (rho b)^P_0 rho^(-N(N-1)/2)
                 exp(rho |ell_i| (m G_1+G_2)).                         (4)

This estimate applies to each image of the same chosen Delta.

## 5. Contradiction and endpoint

Both alpha_j have norm 1, so the center factors in the product of (4) over all three embeddings cancel. Comparing with (3), taking logs and dividing by 3N/2 gives

    K_0(L-1) log rho <= 2 log(2N) + (K_0-1) log b
       + g L [R_star rho m ell_bar + S_star(rho ell_bar + 4 x)],       (5)

where ell_bar=(sum_i |ell_i|)/3. The last 4 x uses four units of q-adic valuation in (3), divided by the three embeddings, and log q=3x. There is just one log b term, because all three conjugates use the analytic estimate, not a height bound at the other two.

For K_0>22000, the elementary factorial integral gives

    2 log(prod_(j=1)^(K_0-1) j!)/(K_0(K_0-1)) > log K_0 - 1.501.

Indeed log j! >= j log j-j and sum j log j >= integral_1^(K_0-1) y log y dy. Evaluating and using log(K_0-1)>log K_0-1/(K_0-1) gives a lower bound greater than log K_0-1.5-(log K_0+.5)/K_0, which suffices by log(22000)<11 and monotonicity of (log z+.5)/z. Consequently, using v<15000,

    b < exp(1.501) * [12*15000+186/8]/220 < exp(8.3).

We also have 2 log(2N)/K_0 <.002 since N=20K_0 and log(40*22000)<14. By (1), rho m ell_bar<60.2 R_u and rho ell_bar+4x<4.002 x. Dividing (5) by K_0, using R_star<(97/8)x, S_star<186R_u and K_0>=110A_0, bounds the right hand side by

    .002 + 8.3 + (17/550)*[(97/8)*60.2 + 186*4.002] = 53.87118.

The left is (L-1)log 20 > 19*2.99 = 56.81. This contradiction proves v<6700. Therefore t<6700.5 and

    q < (6700.5)^3 = 2406642720201/8 = 300830340025.125.

The earlier q<=88448270253 range is already covered, so the bound or that earlier certificate covers every even possibility. The present analytic argument plus the already verified continuous q range through 323448270253 excludes every allowed even m; the earlier merged odd theorem and registered local_test bridge separately cover all permitted odd m. See the complete dependency and evidence index before treating this as end-to-end. The proof uses mathematical estimates and verified independent computational logs, not a formalization in Lean.

Credit: the determinant and Taylor-expansion method follow Michel Laurent, “Linear forms in two logarithms and interpolation determinants II,” Acta Arith. 133 (2008), §2, pp. 329–335, https://www.impan.pl/shop/en/publication/transaction/download/product/82485 . The simultaneous-conjugate argument here uses our own row-rank proof for this grid, centered Cauchy–Schwarz capacity, and an explicit norm comparison; it does not apply Laurent's one-embedding theorem as a black box at a fictitious degree.

For its exact numerical margins, replay `python SimultaneousConjugateDeterminant.py` and `node SimultaneousConjugateDeterminant.js`; both actual stdout files are included.
