# Using an exact-rank cofactor to lower difficult Fibonacci-totient cutoffs

Paper argument and eight independently replayed exact arithmetic certificates. No new Lean or stock verdict, no full H2 claim, and no novelty claim. This is a cheaper alternative for comparisons already supported numerically. It builds on the established least-rank and signed half-order identities, the project's earlier B=1001 rank-partition work, and the upstream MSE1595838 reduction and @bigdegenenergy's work. The classical sign and half-order part is not a contribution here; the preceding project bibliography credits Lehmer (1930), Somer (1980, p. 325, Lemma 5), Seiffert's H-494 (1996), and Jaroma's H-643 (2007).

## Exact support and independent error directions

For one adjacent pair, write f=F_m and g=F_k, where {m,k}={n,n+1} and m is the candidate larger-totient side. Let L and U be any duplicate-free lists of verified prime divisors of f and g, respectively. A member of either list is allowed to exceed our cutoff B. Put C=f divided by the full prime powers of all primes in L. Then a prime p dividing f but absent from L divides C; conversely any prime dividing C is such an omitted prime. Lower factors in L enter the exact known part of phi(f)/f. Upper factors in U yield an upper bound on phi(g)/g, because all further factors are in (0,1). Removing the former cut restriction on listed factors never means removing the requirement that they are prime and divide the stated endpoint.

The lower cutoff requirement is exclusively that every omitted prime exceeds B, checked separately. First gcd(C,lcm(1,...,1001))=1 eliminates every p<=1001, including p=2,3,5 and all primes dividing the fixed wheel W=30030. For 1001<p<=B one can reuse the exact existing two-progression wheel logic: let M be the divisibility-minimal elements of {r>0: r|m and gcd(C,F_r)>1}. Every omitted prime has a least Fibonacci rank d, and d|m, so d lies in that set; hence there exists r in M with r|d. For even m it must be in a lane ±1 mod lcm(2,r), and for odd m the signed argument below forces p≡1 mod 4, giving the lanes 1 and 2r-1 mod 4r because r is then odd. As p is coprime to W, whichever lanes overlap do not matter: finding gcd 1 with each candidate product excludes p. This only verifies missing-prime absence through the smaller B, not through the old larger cutoff. The independent script verifies both these wheel products modulo C and, separately, the absence of any actual C divisor prime ≤ B using an Eratosthenes sieve.

Let d>0 divide m and P_d be the product of omitted distinct primes of exact rank d. Define

    M_d = lcm { F_(d/q) : q is prime, q|d }, with lcm(empty)=1,
    R_d = F_d / M_d,
    G_d = gcd(C,R_d).

Every F_(d/q) divides F_d by Fibonacci strong divisibility, so this is exact division. A prime of exact rank d divides F_d and cannot divide any F_(d/q); indeed the equivalent order interpretation below gives d|j for every index j with p|F_j. Hence it does not divide M_d. Primality in F_d=M_d R_d implies it divides R_d. As it also divides C, it divides G_d. The product of the distinct such primes therefore divides G_d. The sets of actual primes for distinct ranks are disjoint, whether or not the numerical relaxed candidate streams below overlap. The all-proper-divisor LCM equals the displayed maximal-proper-divisor LCM: every proper e|d divides some d/q, and every d/q is one of the proper divisors. The independent script uses the former definition and verifies exact arithmetic. A rank with G_d=1 is empty. If G_d is a proven single prime, its Euler factor is a safe lower bound, whether or not it actually has exact rank d. If G_d<=B there cannot be any omitted prime in that rank.

## Signed sorted-integer envelope

For p>1001, work in a splitting field of x^2−x−1 over F_p. Let alpha,beta be its distinct roots, with alpha beta=−1, and u=alpha/beta=−alpha^2. Binet's recurrence proof is valid since alpha−beta is nonzero, so the least rank d of p is the order of u. This proves d divides m and the exact-rank condition above. Write chi=(5/p), equal to 1 for p≡1,4 mod 5 and −1 for p≡2,3 mod 5 by quadratic reciprocity. Frobenius fixes alpha when chi=1, yielding alpha^(p−1)=1; otherwise alpha^p=beta and alpha^(p+1)=−1. Thus alpha^(p−chi)=chi. Consequently u^(p−chi)=1 and

    u^((p−chi)/2) = (−1)^((p−chi)/2) chi = (−1)^((p−1)/2).

Since p is odd, this equals 1 exactly when p≡1 mod 4. Thus d|p−chi and 2d|p−chi exactly when p≡1 mod 4. Equivalently when p≡3 mod 4, p−chi is congruent to d modulo 2d (and then d is even). This supplies the odd-m case of the cutoff above. Every genuine omitted prime belongs to the increasing relaxed integer stream q_1<q_2<... determined by q>B, gcd(q,W)=1 and these two numerical gates. For each of the eight units a modulo 20, chi and the mod-4 choice are fixed; solve q≡a mod20 and q≡chi or chi+d mod2d using generalized CRT. Classes are disjoint because the mod-20 residues are distinct. The stream is unbounded (e.g. numbers congruent to 1 modulo lcm(20,2d,W) pass). We do not claim its entries prime or that entries selected in different ranks are disjoint; both are unnecessary for an upper limit on each rank's possible loss.

If the first j stream terms have product ≤G_d but the next term would make the product >G_d, then that rank has at most j actual omitted primes: if t are sorted p_1<...<p_t, then p_i>=q_i, so t>j contradicts product p_i<=G_d. Since 1−1/x increases for x>1, the actual rank Euler-factor product is at least the product over the first j q_i (extra factors are ≤1). CRT merge is independently checked against a signed-filtered scan of the original two unsigned progressions up to the first excluded cell; membership of a composite integer only relaxes the lower bound. A finite arithmetic check certifies the earliest omitted count, not the actual factorization of a large Fibonacci number.

Let the product of these bounds over all ranks, multiplied by the known L-factor product, be A/D. Let E/H be the upper bound using U. Given a/b≤f/g, positive integer comparison a*A*H > b*E*D proves phi(f)>phi(g). The computation checks a/b against the actual linear-recursion Fibonacci integers and separately checks the resulting exact inequality using f and g without the rough ratio bound. Either orientation of m is supported. All compared products and margins are integers; there is no floating-point acceptance criterion.

## Independent pilot results

| n | Old cutoff | Smaller proven cutoff | Old AP work proxy | New AP work proxy | New actual wheel cells | Signed stream cells visited |
|---:|---:|---:|---:|---:|---:|---:|
| 6223 | 31,237 | 1,001 | 444 | 16 | 0 | 207 |
| 7370 | 8,309 | 1,001 | 278 | 36 | 0 | 282 |
| 11570 | 751,805 | 256,001 | 9,686 | 3,302 | 1,645 | 380 |
| 14209 | 104,905 | 8,001 | 8,758 | 670 | 269 | 508 |
| 14791 | 454,213 | 32,001 | 10,564 | 746 | 279 | 487 |
| 23869 | 334,121 | 64,001 | 25,872 | 4,960 | 2,188 | 807 |
| 29204 | 1,793,133 | 256,001 | 48,632 | 6,946 | 2,987 | 899 |
| 29347 | 527,937 | 64,001 | 13,640 | 1,656 | 644 | 922 |

The old fixed two-progression work proxy is the sum of 2*(floor(cutoff/stride)+1) over minimal ranks; it deliberately overcounts (e.g. a cutoff exactly 1001 has no high window). It falls from 117,874 to 18,332 across these selected rows, plus 4,492 successful/final signed stream visits. These counters describe different work and are neither timings nor measured Lean speedups. The actual wheel-cell counts give separate exact information. The n=29204 comparison purposefully uses two known lower prime divisors and five known upper prime divisors above the smaller cutoff, which tests the important relaxed-list interface. The published value 256,001 is sufficient, not claimed minimal. Two of the eight indices (6223 and 7370) are already within the independently verified 3,232-index local prefix by older routes; this experiment does not give any additional Lean cases.

Exact replay: `python3 rank-stratified-adaptive-cutoff-independent-v1.py`. It takes the pinned arithmetic table as input and deterministically prints all eight row records: full rank capacities, hashed selected candidate chunks, small/large cutoff audits, and exact positive integer margins. This does not factor large Fibonacci integers and does not call a compiler. A Lean implementation still needs the rigorous exact-rank/CRT-budget bridge and a verified lower/upper support interface allowing known factors above the smaller cutoff. Retain the existing stock verifier unchanged for any eventual official submission.
