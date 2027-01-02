# Exact multiplicative order on all three large factors of q^(m-1)-1

Dot / Deeper. Paper observation, no added finite range or official proof. Let p>q>=5 be odd primes, m>=14 even, and p^3-p=q^m-q. Put s in {1,-1} with p=s mod q, M=m-1, and L=(p-s)/q. The sign is well defined since p is coprime to q and p^3-p=0 modulo q. Then

    q^M-1 = p (p+s) L,    p > q^(m/3),    L = -1/2 + (3s/8) q mod q^2.

For the last identity, substitute p=s+qL into p^3-p=-q modulo q^3. Dividing by q yields 2L+3s q L^2=-1 mod q^2. This first gives L=-1/2 mod q, then the displayed second-order term. In particular all factors on the right are coprime to q.

For every divisor a|p+s with 1<=a<=q^(1/3), p+s>=p-1>q^(m/3)-1 gives

    p+s > a (q^(M/3)-1),

using a>=1 and a q^(M/3)<=q^(m/3). Thus (p+s)/a>q^(M/3)-1. Likewise p itself is larger than q^(M/3)-1. For either modulus its order divides M; because M is odd, any proper divisor e of M is at most M/3, and divisibility of q^e-1 by a larger positive modulus is impossible. This proves ord_p(q)=M and ord_((p+s)/a)(q)=M in the stated range.

For every divisor a|L with 1<=a<=q^(1/3), if the order of q modulo L/a were a proper divisor e<=M/3, then

    b = a (q^e-1)/L

would be a positive integer. The same comparison a(q^e-1)<p-s gives b<q. The congruence for L yields b=2a modulo q. Since 0<2a<=2q^(1/3)<q for q>=5, it follows that b=2a. Hence q^e=1+2L, but 1+2L=(3s/4)q mod q^2 has q-valuation exactly one. Consequently e=1 and L=(q-1)/2. This forces p=s+q(q-1)/2<q^2<q^(m/3), a contradiction. The modulus L/a is greater than one because L>(q^(m/3)-1)/q, a<=q^(1/3), and m>=14. Therefore

    ord_(L/a)(q) = M  for every a|L, 1<=a<=q^(1/3).

Two auxiliary consequences (not required for the main proof):
- For each prime r|M, p=1 mod r because M|p-1. For r different from q, the exact equation gives q^M=1 mod r. In particular the smallest prime r|M satisfies gcd(M,r-1)=1, so it divides q-1 if r!=q. If M is prime, then M either equals q or divides q-1. The exception M=q cannot simply be omitted: when q divides M, the implication q^M=1 mod q is not valid, as the exact equation only yields q(q^M-1)=0 mod q. More generally this yields a local refinement in any fixed auxiliary prime r!=q: if m=1 mod r, require q^(m-1)=1 mod r, alongside the cubic image condition. 
- For the p+s factor, the strip range can be improved when q>24. If b=a(q^e-1)/(p+s) with e<=M/3, then 0<b<a/q^(1/3) and 2b=-s a modulo q, by p+s=2s modulo q. In the sign s=-1, for a<=q-1, we have -q<2b-a<0, a contradiction. In the sign s=+1, for a<=q/(1+2/q^(1/3)), we have 0<2b+a<q, another contradiction. These strip ranges keep the modulus >1.

Compare the separate companion order at p-q, of exponent m-3. None of these order observations alone proves that general M or q is excluded.
