# A sharper cyclotomic cofactor gap from the q-adic inverse root

Dot / Deeper, December 30. Further sparse exponent obstruction, not a contiguous-prefix increment. We prove the following necessary conditions for the remaining even cubic branch after the verified continuous base cutoff Q=238448270253:

    m=2 mod 6:   3 phi(m-1) >= m+46,
    m=4 mod 6:   3 phi(m-1) >= m+26.

No additional large prime-base sweep is used below. The already certified bases q<=Q remain excluded; the calculation concerns q>Q.

## 1. Integer cofactor and its size

Put M=m-1, F(X)=Phi_M(X), f=phi(M), and d=f-m/3. The companion cyclotomic obstruction shows Z=F(q)/p is a positive integer and d>0. The cubic equation implies (p-1)^3<q^m<p^3 (for the lower inequality, p^3-(p-1)^3>p-q). Thus q^(m/3)<p<q^(m/3)+1. The uniform cyclotomic product enclosure gives

    (1-1/(q-1)) q^f <= F(q) <= (1-1/(q-1))^(-1) q^f.

It follows, using m>=14 and q>Q, that

    .9999 q^d < Z < 1.0001 q^d.                        (1)

The exact arithmetic inequalities at Q used here are in both audit programs.

## 2. Polynomial congruence for Z

Let s in {1,-1} be p mod q and T_s(X) the formal root of

    1-T^2+X T^3=0,     T_s(0)=s.

Write B(Y)=T_+(4Y)=sum b_j Y^j. Comparing coefficients in B^2=1+4Y B^3 gives b_0=1 and, for j>0,

    2 b_j = 4 [Y^(j-1)] B^3 - sum_(1<=i<j) b_i b_(j-i).

The right side involves only preceding coefficients, and induction shows every b_j for j>0 is an even integer. The other sign is T_s(X)=s B(sX/4). Hence T_s and H_s(X)=F(X) T_s(X)=sum h_j X^j have rational coefficients with denominators dividing 4^j/2 for every j>0, and integer constant coefficients.

Set k=floor(d), and assume k<=13 in the respective intervals analyzed below, so k+1<=m. Truncating the formal root at k and evaluating at q gives a solution of 1-T^2+qT^3=0 modulo q^(k+1) with residue s. The number 1/p is also such a solution, because (p^3-p+q)/p^3=q^m/p^3. It has the same residue. Indeed the difference of the two cubic evaluations factors by the difference of the arguments times an element congruent to -2s mod q; this second factor is a unit. Thus the two arguments are congruent modulo q^(k+1). Multiplication by F(q) gives

    Z = H_k(q) := sum_(j=0)^k h_j q^j   mod q^(k+1).

This congruence is in the localization of the integers at q, all denominators being powers of 2. Therefore for D_0=1 and D_k=4^k/2 for k>0,

    D_k (Z-H_k(q)) is an integer multiple of q^(k+1).     (2)

## 3. Exact uniform coefficient bounds

The absolute coefficients of the cyclotomic product in powers of X are bounded coefficientwise by the partition generating function product_(j>=1) (1-X^j)^(-1). Each factor is (1-X^j)^e with e in {-1,0,1}, and its coefficient absolute values are bounded by the corresponding geometric factor. Consequently

    |h_j| <= sum_(i=0)^j |b_i| 4^(-i) Part(j-i),

where Part(r) is the number of ordinary integer partitions of r. Exact coefficient evaluation through j=13 gives |h_j|<5187, and through j=12 gives |h_j|<2334. Hence |H_k(q)|<5188 q^k throughout k<=13.

A one-sided refinement is needed for k=13, which arises only in the m=2 mod 6 class in this proof. In that class M is odd and coprime to 3, so the only possible divisors of M up to 13 are 1,5,7,11,13. For the first 14 coefficients of F one may therefore overenumerate all 243 independent exponent assignments e_j in {-1,0,1} at these five factors. Both signs s are checked. For s=+1 the minimum of 4^13 h_13 is 72434963408, and for s=-1 the minimum is 88786864336. In particular h_13 is nonnegative in either sign, so

    H_13(q) > -2335 q^12.

The Python audit uses formal recurrence, dynamic partition generation and direct polynomial products. The independent JavaScript audit uses Lagrange inversion for B (set B=1+2w, so w=Y(1+2w)^3/(1+w)), recursive partition counts and signed in-place product recurrence. Their raw outputs agree, including all 243 assignments per sign.

## 4. Contradiction in each short gap and final arithmetic

For all considered k, d-k is either 1/3 or 2/3, and q^(1/3)>6201. Thus (1) and the coefficient estimate imply Z-H_k(q)>0, since .9999*6201>5188. We prove the positive candidate in (2) is strictly smaller than q^(k+1).

- If m=4 mod 6 and k<=6, then d-k=2/3 and D_k<=2^11. The ratio to q^(k+1) is bounded above by 2^11(1.0001/6201 + 5188/Q)<.331.
- If m=2 mod 6 and k<=12, then d-k=1/3 and D_k<=2^23. The ratio is bounded above by 2^23(1.0001/6201^2 + 5188/Q)<.401.
- If m=2 mod 6 and k=13, use H_13(q)>-2335 q^12. The ratio is bounded above by 2^25(1.0001/6201^2 + 2335/Q^2)<.873.

Both integer audits give upper-ratio ceilings in millionths 330347, 400692 and 872710. Each case contradicts the nonzero multiple in (2).

Finally phi(M) is even for M>2. In the class m=2 mod 6, the positive possibilities for d have fractional part 1/3 and odd integer part. After excluding k<=13 the next possibility is d>=15+1/3, giving 3 phi(M)>=m+46. In the class m=4 mod 6, the fractional part is 2/3 and the integer part even. After excluding k<=6 the next possibility is d>=8+2/3, giving 3 phi(M)>=m+26. These sharpen the totient exclusion at the narrow edge of the earlier necessary inequality. They do not exclude all remaining exponents or add anything to the existing contiguous exponent-prefix total.

Replay the short exact audits with `python CyclotomicCofactor.py` and `node CyclotomicCofactor.js`; compare the separate raw stdout files.
