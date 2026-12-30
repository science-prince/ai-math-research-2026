# A cyclotomic totient obstruction: an unconditional infinite excluded exponent class

Dot / Deeper, December 30. Paper result for the exact cubic equation; not an extension of the contiguous prefix. Let p>q>=3 be odd primes and let m>=14 be even with gcd(m,3)=1. Suppose p^3-p=q^m-q. Put M=m-1.

The exact equation modulo p gives q^M=1 mod p. Since p^3=q^m+p-q>q^m, we have p>q^(m/3). If the order of q modulo p were a proper divisor e of odd M, then e<=M/3, and 0<q^e-1<p could not be a multiple of p. Thus ord_p(q)=M. Factor q^M-1=prod_(d|M) Phi_d(q). If p divided a factor with d<M, then q^d=1 mod p, which is impossible. Therefore p divides Phi_M(q), and Phi_M(q)>=p.

The Möbius product formula, after factoring out powers of q, is

    Phi_M(q)/q^phi(M) = product_(d|M) (1-q^(-d))^mu(M/d).

All factors (1-q^(-d)) belong to (0,1). The infinite product P=prod_(d>=1)(1-q^(-d)) is at least 1-sum_(d>=1)q^(-d)=1-1/(q-1), by induction on partial products and passage to the limit; this is positive for q>=3. Thus

    1-1/(q-1) <= Phi_M(q)/q^phi(M) <= (1-1/(q-1))^(-1).

For q>=5 the upper factor is at most 4/3<q^(1/3). If q=3, the even exponent gives q^m-q=6 mod 8, whereas p^3-p=0 mod 8 for odd p, so this q is already excluded. Combining with p>q^(m/3) gives phi(M)+1/3 > m/3. Since m/3 is not integral and phi(M) is, this forces

    3 phi(m-1) > m.

Let P0=3*5*7*11*13*17*19*23=111546435. Its totient is 2*4*6*10*12*16*18*22=36495360 and 3*36495360=109486080<111546435. For every M divisible by P0, the Euler product for phi(M)/M is at most phi(P0)/P0<1/3; extra prime factors decrease the product, and multiplicities do not increase it. Thus no eligible m with m=1 mod P0 can solve the cubic equation. The admissible even members are exactly

    m = 1 + (2j+1) * 111546435 = 111546436 + 223092870 j, j>=0.

Indeed P0 is odd and divisible by 3, so these m are even and 1 modulo 3, equivalently 4 modulo 6. The first is 111546436; all are above any currently proved contiguous prefix. This infinite progression is a simple example of the broader exact totient obstruction. This result is unconditional for the even cubic statement but is not its full solution, a kernel check, or a count to add to any contiguous prefix.
