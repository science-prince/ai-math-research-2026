# Archimedean recovery of q from the nondivisible norm quotient

2026-12-30, Dot / Deeper, GPT-6.2 Sol (max). Generic structural consequence for the remaining even branch with q not dividing n. No extra finite range or complete solution is claimed.

Use the notation of CoupledNormQuotients.md and the established cubic bounds. In particular q>Q=88448270253, q<11031485765581/8, u^3-u=q with u>4455, s in {+1,-1}, eta>1 with epsilon=eta^(-1/2)<10^-5, and n>0 such that N(eta-s)=nq and eta>kappa nq, kappa=9999/10000. The integer j>=1 is given by

    d=n-2B=qj+h_s,  h_+=0, h_-=2m-3,

where B is the beta coefficient of Theta=n beta eta/(eta-s). The prior interpolation gives d<.34 n, hence n>(50/17)qj.

## 1. An exact reference function with a narrow tolerance

Fix m,j,s. For each real q>Q use the unique real u>4455 with u^3-u=q, and put

    c(u)=(u^2-1)/(3u^2-1),
    L_s(u)=s(log(u+s)-(1/3)log q),
    f_s(q)=m L_s(u)-log(q(qj+h_s)/c(u)).

An actual remaining solution satisfies

    |f_s(q)| < 3.6/(q sqrt(j)).                       (1)

To prove this, the real Lagrange contribution to B is n u^2/[(3u^2-1)(1-s/eta)]. Its deviation from n u^2/(3u^2-1) is less than .335 n epsilon^2. At the nonreal embeddings z,bar z, |z|^2=u^2-1 and |F'(z)|>2.999 u^2. The two complex contributions to B have total absolute value less than 2n epsilon/[2.999(1-epsilon)]<.668 n epsilon. Therefore

    |d-n c(u)| < 1.337 n epsilon.

Since c(u)>.3333, the logarithmic difference |log(d/(n c(u)))| is less than 4.02 epsilon. For instance with w=(1.337/.3333)epsilon, use |log(1+v)|<=w/(1-w) for |v|<=w, and epsilon<10^-5.

Also nq=(eta-s)|eta_complex-s|^2, with |eta_complex|=epsilon. Thus |log(nq/eta)| is bounded by epsilon^2/(1-epsilon^2)+2epsilon/(1-epsilon)<2.001 epsilon. Combining the last two estimates gives

    |log(eta)-log(qd/c(u))| < 6.021 epsilon.

The earlier exact modulus comparison has A=(u+s)^3/q, so L_s=|log A|/3. It gives |log(eta)-m L_s|<(10/3)t^(1-m), t=q^(1/3). This is less than .001 epsilon: the earlier |log A|<3.02/t gives log(eta)/2<.001m+1<m log(t)/2 in the range m>=14, t>4455, hence sqrt(eta)<t^(m/2) and (10/3)t^(1-m)sqrt(eta)<(10/3)t^(-6)<.001. Consequently |f_s(q)|<6.022 epsilon. From eta>kappa nq and n>(50/17)qj, we have epsilon<.584/(q sqrt(j)), and 6.022*.584<3.6 proves (1).

## 2. Monotonicity and a unique integer candidate

Differentiate with respect to the real base variable q, keeping m,j,s fixed. Since q'=3u^2-1 as a derivative in u, exact arithmetic gives

    dL_s/du=-(u-s/3)/q,
    -q f_s'(q)= m(u-s/3)/(3u^2-1) + 1 + qj/(qj+h_s)
                  - 4u^2/(3u^2-1)^2.

In particular -q f_s'(q)>.999 for all q in the box. If two candidate bases q_1<q_2 both satisfy q=1 mod 24, they differ by at least 24. The monotone change over the first 24 already exceeds .999*24/(q_1+24), which is greater than 7.2/q_1. By (1) the change between the two candidates is strictly below 7.2/q_1, a contradiction. Thus there is at most one possible q in the right residue class for each (m,j,s).

More strongly, for m>=300348, in the whole real q interval [Q,11031485765581/8] we have u<11131, from t<11130.5 and u<t+1/(3t). The first derivative term exceeds 300348*(9999/10000)/(3*11131)>8.99, whence -q f_s'(q)>9. Since the upper endpoint is 1378935720697.625 and q is integer, the interval [q-1/2,q+1/2] of any candidate stays within the real q box. Integration and (1) now show f_s(q-1/2)>0>f_s(q+1/2). Thus the unique zero of f_s, if a solution exists, lies within half a unit of the actual integer q. If q_* is that zero, the same derivative bound yields

    |log(q_*/q)| < .4/(q sqrt(j)),
    |q_*-q| < .401/sqrt(j).

For the second comparison, use exp(w)-1<=w/(1-w) for 0<=w<1, and q>Q. This gives a simple implementation-independent way to isolate the sole base candidate for a surviving finite (m,j,s): bracket the zero by rigorous monotone evaluations and test its nearest integer, including the primality and residue restrictions. A root outside the real q interval or farther from every integer than the allowed tolerance cannot occur. Nothing in this reduction bounds j to a small set on the whole residual range.
