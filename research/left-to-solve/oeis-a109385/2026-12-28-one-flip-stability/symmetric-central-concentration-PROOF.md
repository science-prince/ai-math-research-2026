# A109385: asymptotic separation of central prime faces and tail bonus

Scope: a consequence of the exact symmetric optimum, not an upper bound for arbitrary Boolean functions or an advance on unrestricted H2. Earlier exact dynamic tables and the new strict Lean symmetric comparator give the finite formulas. This short asymptotic calculation is paper-only.

Let n >= 3, w=floor(n/3), a=floor((n+1)/3), c=floor((n+2)/3). Thus a+w+c=n. Let P(n)=n!/(a! w! c!) be the count of prime faces from the central run, and let S(n) denote the symmetric optimum. Write T(n,k)=C(n,k)C(k,floor(k/2)). The exact symmetric formula reads
  S(n) - P(n) = B_n(a-2) + B_n(c-2),
  B_n(k) = T(n,k) + B_n(ceil(k/2)-2) for k>=0,
with B_n(k)=0 for k<0. (One can use k+1 rather than k as a nonnegative Lean recurrence index.)

For any three fixed positive fractions alpha_i summing to 1, with nonnegative integer m_i=alpha_i n+s_i, bounded s_i and sum s_i=0, Stirling gives
  n!/prod m_i! = ((2 pi n)^(-1)) * (prod alpha_i)^(-1/2)
    * exp(n H(alpha)) * prod alpha_i^(-s_i) * (1+O(1/n)).
This follows by expanding log(alpha_i n+s_i) through its linear term, summing the s_i log n and linear s_i terms to zero, and applying Stirling to all fixed-proportion factorials. The error is uniform in all the bounded integer-rounding shifts used here. In particular P(n)=(3 sqrt(3)/(2 pi)) 3^n/n * (1+O(1/n)).

The first left and right tail ends k are a-2 and c-2, and write delta=k-n/3. The factorial parts in T(n,k) are (floor(k/2),ceil(k/2),n-k), whose fractions alpha are (1/6,1/6,2/3). The first two shifts sum to delta, and the last is -delta, so prod alpha_i^(-s_i)=4^delta. On this vector H=log 3-(log 2)/3 and prod alpha_i=1/54; on the balanced vector the respective values are log 3 and 1/27, with the rounding factor exactly 1. Therefore
  T(n,k)/P(n) = sqrt(2) * 4^delta * 2^(-n/3) * (1+O(1/n)).
The first two rounding shifts are allowed to differ, even when k is odd: they have equal alpha and only their sum matters. Consequently the coefficient depends on n mod 3, not n mod 6.

All subsequent tail indices are <= n/6 for large n, and there are O(log n) such terms since the recurrence roughly halves a positive index. For p=k/n, one has C(n,k) <= exp(n[-p log p-(1-p)log(1-p)]), by taking the corresponding term of the binomial probability 1; C(k,floor(k/2)) <= 2^k. Thus T(n,k) <= exp(n g(p)), g(p)=-(1-p) log(1-p)-p log p+p log 2. On [0,1/3] g is increasing because g'(p)=log(2(1-p)/p)>0 in the interior and g is continuous at zero. Its value at 1/6 is strictly below g(1/3), so later tails are exponentially smaller than the first two even after the O(log n) factor and the factorial factor n. More explicitly, their relative bound is O(n log n exp(-n[g(1/3)-g(1/6)])) with respect to a first tail term.

Combining,
  (S(n)-P(n))/P(n) = C_r * 2^(-n/3) * (1+O(1/n)), r=n mod 3,
where
  C_0 = sqrt(2)/8,
  C_1 = sqrt(2) * (4^(-7/3) + 4^(-4/3)),
  C_2 = 2 sqrt(2) * 4^(-5/3).
For example n=3m+1 gives delta values -7/3 and -4/3. So an exponentially close to one fraction of the prime faces in any symmetric maximizer lie in its central rank band. This statement compares the exact central mass with the exact full symmetric score, not the polynomial-error leading Stirling approximation itself.

No priority claim is implied. Finite BigInt replay is separate; its scaled ratios are display-approximated after computing exact integer counts, and are not the proof.
