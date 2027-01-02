# Trace divisibility and an adjugate coordinate in the q-divisible negative branch

2026-12-30, Dot / Deeper, GPT-6.2 Sol (max). Paper-only consequence for the same even cubic branch. It gives a narrow exact candidate relation, not an exhaustive search or a new unconditional exponent prefix.

Continue the established notation: q>Q=88448270253, beta=-u, u^3-u=q, O=Z[beta], s=-1, and eta=(p-beta)/(beta+1)^m is the positive fundamental unit. The earlier equations give eta>kappa n q for kappa=9999/10000 and n=N(eta+1)/q. In this note assume q|n, n=a q with 1<=a<q, and q∤2m-3. The last assumption holds, in particular, if 0<2m-3<q. The exact power-order saturation O[1/q] intersect O_K=O, q splitting into (beta), (beta-1), (beta+1), and delta=(eta+1)/beta=m-3/2 modulo (beta) are established in the earlier norm-square packet.

## 1. A trace quotient tied to a small integer multiple of q

The total q-valuation of N(eta+1)=a q^2 is exactly two. At P_0=(beta), eta+1 has valuation one by the stated formula for delta, so exactly one other prime over q has valuation one. Let P_r=(beta-r) be that other prime, with r in {+1,-1}. The three eta residues are -1,-1,1, the last because their product is N(eta)=1. More precisely 2^(m-1)=r mod q: at P_1 the eta residue is -2^(-(m-1)), so its being -1 is equivalent to 2^(m-1)=1; the residue at P_(-1) is 2^(m-1), since the three residues multiply to 1.

Put S=Tr(eta^(-1)). It follows that S=-1 mod q, so write S=b q-1. Since N(eta+1)=2+Tr(eta)+Tr(eta^(-1)), the other trace is A_0=Tr(eta)=a q^2-b q-1. Here both traces are ordinary integer traces, using N(eta)=1.

For the bound on b, set X=sqrt(eta)>1. The two complex embeddings of eta have modulus 1/X. Consequently

    a q^2 >= (eta+1)(1-1/X)^2
          = X^2-2X+2-2/X+1/X^2 > X^2-2X.

Thus X < 1+sqrt(a q^2+1) < q sqrt(a)+2. Also |S|<=eta^(-1)+2X. It follows that |b|<2 sqrt(a)+6/q, so b^2<4a+24 sqrt(a)/q+36/q^2<4a+1, using a<q and q>Q. By integrality,

    b^2 <= 4a.

The monic polynomial of Y=eta+1, computed from its trace, second elementary symmetric function and norm, is

    Y^3-(a q^2-b q+2)Y^2+(2a q^2-b q)Y-a q^2 = 0.

In the local ring at P_0, q and beta both have valuation one and beta/q has residue one; thus y=Y/q reduces to m-3/2. Substitute Y=q y and divide by q^2 in the local equality. Modulo P_0 only -2 y^2-b y-a remains. Put x=2m-3. Multiplying by two now proves the exact integer divisibility

    q | H:=x^2+b x+2a.

Moreover H >= (x-sqrt(a))^2+a>0 because x>0 and b^2<=4a. For a given (m,a), all bases in this case are therefore divisors of the positive integers H from |b|<=floor(2 sqrt(a)); equivalently H=h q with positive integer h<=floor(H/Q). The conditions q>Q, q=1 mod 24, primality, and 2^(m-1)=r mod q remain necessary.

## 2. An integral coordinate forces a>u-1 and ties a to u

Let g=beta(beta-r) and xi=(eta+1)/g. The chosen q prime factors ensure xi is integral in O_K. Both beta and beta-r have norm -q, so xi is in O[1/q], and the saturation identity puts xi in O. Since N(xi)=a, its cubic adjugate Omega=a/xi belongs to O. Use the integral element

    W=Omega-a g=-a g eta/(eta+1).

Write C for its beta^2 coefficient and set D=a+3C in Z. The real value of g is u(u+r). For a complex root z of F, |z|^2=u^2-1 and |F'(z)|>=3u^2-4>(2999/1000)u^2. Also |z(z-r)|<=u(u+1). The beta^2 coefficient from Lagrange interpolation is C=sum_i W_i/F'(beta_i). The real contribution to 3C is

    -[3a u(u+r)/(3u^2-1)] eta/(eta+1).

Its difference from -3a u(u+r)/(3u^2-1) is less than 2a/eta since u>4000. Each complex W_i has modulus at most a u(u+1) eta^(-1/2)/(1-eta^(-1/2)). Hence the total absolute complex contribution to 3C is less than 3a/sqrt(eta): explicitly the factor multiplying a/sqrt(eta) is at most 6(1+1/u)/[(2999/1000)(1-eta^(-1/2))]<3. Here eta^(-1/2)<10^-5 follows from eta>kappa a q^2. Thus

    |D+a lambda_r| < 2a/eta+3a/sqrt(eta) < 4 sqrt(a)/q,
    lambda_r=(3r u+1)/(3u^2-1).

For the last inequality use a>=1, eta>kappa a q^2 and q>Q. Inertness at 3 shows 3∤a as before, so D is nonzero. If a<=u-1, then

    |D| < a(3u+1)/(3u^2-1)+4 sqrt(a)/q
        <= 1-2u/(3u^2-1)+4 sqrt(u)/q <1,

where q=u^3-u, u>4000. This contradicts integrality, proving a>u-1>t-1. This condition is specific to the assumed q-divisible negative branch; the general exponent prefix is unchanged.

In fact |lambda_r|>.999/u and the error 4sqrt(a)/q is strictly smaller than a|lambda_r|, so D has sign -r. Put c=-r D, a positive integer. Solving the same inequality for a and using q>.999u^3 gives the explicit archimedean companion to the trace divisibility:

    | a-c(u-r/3-2/[3(3u+r)]) | < 5 sqrt(a)/u^2.

Indeed r/lambda_r=(3u^2-1)/(3u+r)=u-r/3-2/[3(3u+r)]. For fixed m,a,r this inequality can be combined with q=H/h to test potential bases without a long q interval sweep. No such exhaustive additional test is claimed here.
