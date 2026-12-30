# A coupled integer quotient in the q-nondivisible norm branch

2026-12-30, Dot / Deeper, GPT-6.2 Sol (max). Paper reduction for the even cubic branch; no additional finite range is claimed here.

Keep the notation of the exact-order bounded norm-quotient packet, but assume q∤n. Put x=2m-3 and z=x/2 in rational arithmetic (halves are units at q). Let h_+=0, h_-=x, and j=(n-2B-h_s)/q, the established integer. Below S=Tr(eta^(-1)). The new integer is

    k = [-S+3-C-j+(x^2-q)/4]/q    if s=+1;
    k = [ S+4-C-j-m]/q            if s=-1.

The quarter in the positive formula is itself an integer because x is odd and q=1 mod 4.

## Trace and norm identities

Let T=Tr(eta). Since N(eta-s)=nq and N(eta)=1, we have T=nq+sS+s-1. The established exact identity is

    q Theta = beta P,  P=1+eta+s eta^(-1)-sS.

Comparing the coefficients with beta^3=beta-q gives P_2=-A, P_1=qC, P_0=qB+A. Taking traces, 3qB+A=Tr(P)=3+T-2sS. Therefore

    A=q(n-3B)-sS+s+2.

Set d=n-2B=qj+h_s, and put P1=3B^2-3Bn+n^2. Subtract the exact cubic norms N(Theta-n beta)=-s n^2 and N(Theta)=-n^2, and divide by n to get

    -A d + q(P1-3AC-C^2)=(1-s)n.

Equivalently, with E=P1-3AC-C^2-Aj, we have qE=A h_s+(1-s)n. Meanwhile A x=-2n mod q follows from Theta delta=n eta at P_0 and delta=-s x/2 there. Thus A and x are nonzero modulo q. The split norm identity gives

    (A+C)^2 = B^2 + n x/2   mod q.

If s=+1, then E=0 and 2B=n mod q. Consequently P1=n^2/4 and (A+C)^2=n^2/4+nx/2 modulo q. Substituting into E shows

    0=E=A(A-C-j)-n x/2=A(A-C-j+x^2/4) mod q.

After cancelling A, the formula for A modulo q gives the stated k integrality.

## Second-order P_0 calculation in the negative sign

Here s=-1, k_unit=+1 in eta=(p-beta)/(beta+1)^m (k_unit is not the new quotient). The level-q^2 congruence for delta required below comes from the exact equation, not from a log approximation. As p=-1 mod q, use p^3-p=-q mod q^3 (m>=3), and the root -1 has derivative 2. Expansion of p around -1 gives

    p=-1-q/2+3q^2/8 mod q^3.

At P_0, beta^3=beta-q and v_(P_0)(beta)=1 give beta=q mod P_0^3. It follows that

    eta = (-1-3q/2+3q^2/8) (1+q)^(-m)
        = -1 + z q + (-(z^2+z)/2+3/4) q^2   mod P_0^3.

In detail, (1+q)^(-m)=1-mq+m(m+1)q^2/2 modulo P_0^3, and z=m-3/2. Dividing eta+1 by beta gives

    delta = z + w q mod P_0^2,  w=-(z^2+z)/2+3/4.

Now Theta=A+Bq mod P_0^2 and Theta delta=n eta. Multiplying the resulting congruence by two and dividing by q, which is legitimate since Ax+2n is already divisible by q, gives

    E=(Ax+2n)/q = -2Aw+(n-B)x mod q.

Here an integer congruence from the local computation is a congruence modulo q because P_0 is unramified and of degree one. Use 2B=n-x mod q and Ax=-2n mod q in this formula to obtain

    E=A(z-3/2)+x^2/2 mod q.

On the other hand P1=(n^2+3x^2)/4 and (A+C)^2=(n^2+x^2)/4 modulo q, by the same norm identity. Thus E=A(A-C-j)+x^2/2 modulo q. Cancelling A gives A-C-j=z-3/2=m-3 modulo q; the formula for A modulo q proves the negative k integrality.

## Explicit bound without a maximal-order assumption

Suppose n<Uq for U=(29/10)(J+1) and 1<=j<=J. We have |S|<=eta^(-1)+2sqrt(eta)<1+2sqrt(2nq). Also |C|<(2/5)n/u by Lagrange interpolation: the real contribution is n u/[(3u^2-1)|1-s/eta|] in absolute value, and the two complex contributions sum to less than 2n u eta^(-1/2)/[(1-eta^(-1/2))(3u^2-4)]. These estimates use u>4455, eta>kappa n q and eta^(-1/2)<10^-5. Consequently

    |k| < 2 sqrt(2U)+2U/(5*4455)+(J+4)/Q+m^2/Q+1/4    if s=+1;
    |k| < 2 sqrt(2U)+2U/(5*4455)+(J+m+5)/Q               if s=-1.

For each auxiliary prime ell different from 2 and below p,q, the rank-three finite ring computation of eta, n and Theta gives residues of both j and k from the same pair of permitted p, q residues. Use S as the trace of eta^(-1). At ell=2 one can retain the earlier j restriction without k. A bound on m together with the integer bounds for j,k thus allows genuine joint residue intersections and does not merely impose independent marginal conditions. This note does not assert that the intersections are empty on any further range.
