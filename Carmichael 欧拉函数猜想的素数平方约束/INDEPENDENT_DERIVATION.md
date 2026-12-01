# Independent derivation (recorded before reading existing solutions)

Unique target: for a positive n with no distinct totient mate, every prime p such that (p-1)^2 divides n satisfies p^2 divides n.

For a positive a dividing b, the identity phi(gcd(a,b))*phi(a*b)=phi(a)*phi(b)*gcd(a,b) gives phi(a*b)=a*phi(b) by cancellation.

Suppose p does not divide n. Write n=(p-1)*k. The square-divisibility hypothesis gives (p-1)|k, so phi(n)=(p-1)*phi(k). Coprimality gives phi(p*k)=(p-1)*phi(k), but p*k differs from n because k>0 and p differs from p-1. This contradicts uniqueness.

If p divides n but p^2 does not, write n=p*k with p not dividing k. Since p is coprime to p-1, (p-1)^2|n implies (p-1)|k. Then phi(n)=(p-1)*phi(k)=phi((p-1)*k), again with a distinct positive argument.

Apply the theorem at p=2 (1 divides everything), then p=3 using 4|n, p=7 using 36|n, and p=43 using 1764|n. Pairwise coprimality yields 4*9*49*1849 = 3261636 dividing n.

This is a necessary condition for Carmichael counterexamples, not a proof of the full conjecture. It is a classical elementary result; no novelty in mathematics is asserted.
