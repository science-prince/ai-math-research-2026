# Sublinear exact dyadic boundary parity and infinite valuation strata exclusion (A182510)

## 1. Scope and attribution

This is a theoretical and computational refinement of the exact bit-parallel borrow sieve and the arbitrary-boundary quotient inverse already on the same personal research PR #465. It computes two normalized boundary parity bits at a dyadic scale k without traversing the full original orbit to time 3·2^k. The proof applies to every integer k; independently implemented evaluations are finite through k=48. The resulting parity gate rules out entire infinite-in-u boundary valuation strata, not just a finite prefix. It does NOT prove the full eight-zero conjecture or all three registered R3.H2.R1 phase exclusions; no Lean/stock checker was run.

Original signed recurrence and statement: OeisA182510.conjecture1, formal-conjectures 9097e2f FormalConjectures/OEIS/182510.lean, blob 63a642857837b5746b16043dce09c8d1a48ce53d. The Alex Ratushnyak conjecture is that exactly eight indices have a(n)=0. The official dyadic period, normalized half-period phase correction and gain mechanisms are prior work (@marcusbuffett in R1 c66cb940611bd57e2992b101adc7ada4d8174ea4; @MrSeizy R2 e5e5ac4d090adaafb370b186757623339423ccf1). Original fixed sieve @Interne52105110 R3 and first-new-zero phases @billylubanski R3.H2.R1 blob 494eba385d445a4398d3d759332610b645aec175. We retain those attributions. We use BoundaryBridge.md's exact boundary tests and BitParallel.md's binary borrow identity; the novelty of this scope is the weighted half-fold algorithm and consequent evaluation of entire high-valuation classes, not the prior half-period shift theorem itself.

Throughout the proof use signed infinite two's-complement XOR and Euclidean low bits, never fixed-width truncation of actual signed integers. All arithmetic in bit/parity sums below is in F₂ unless labeled integer. Extend the reversible sequence to negative indices, a(−2)=a(−1)=0, as in the previous packet. This lets the original sequence run from these two zero signed seeds and masks 0,1,2,... .

## 2. Carry words and the known half-period phase shifts

For l≥0 use M_l=2^l, P_l=3M_l. Let r_l(n)=a(n) mod M_l, b_l(n)=bit_l(a(n)), e_l(n)=bit_l(n). Let C_l(n) be the borrow bit:
    C_l(n)=[r_l(n)−((r_l(n−1) xor (n mod M_l))−r_l(n−2))]/M_l.
The numerator is zero or M_l. C_0=0. The already verified dyadic period r_l(n+P_l)=r_l(n) makes C_l periodic with period P_l; invertibility of the original modular recurrence extends the period from n≥0 to −1,−2 and all negative indices. The initial b_l(-2)=b_l(-1)=0. From the previous bit-parallel proof,
    b_l(n)=b_l(n−1)+b_l(n−2)+e_l(n)+C_l(n) mod2,               (1)
and, as a Boolean expression or polynomial over F₂,
    C_{l+1}(n)=x c+x(1+y)+c(1+y),                             (2)
where x=b_l(n−2), y=b_l(n−1)+e_l(n), c=C_l(n). This is majority of (x,c, NOT y), i.e. exactly the underflow of y−x−c in ordinary integers.

Define s_l(n)=(a(n+P_l)−a(n))/M_l mod2; it is well-defined by r_l periodic. Equivalently it is b_l(n+P_l)+b_l(n). Shifting masks by P_l flips the bit at l because P_l/M_l=3 is odd; lower bits agree. The mod2 difference of the shifted and original recurrence is
    s_l(n+2)=s_l(n+1)+s_l(n)+1.
It follows immediately that s_l(n) has period three. Write s_l=(s_l[0],s_l[1],s_l[2]) with
    s_l[2]=s_l[0]+s_l[1]+1.
This is the prior half-period phase correction, also obtained by the lifting argument in existing R1. In particular s_l[0]+s_l[1]+s_l[2]=1. We use (where n mod3 is taken even for negative n)
    b_l(n+P_l)=b_l(n)+s_l[n mod3].                            (3)
As the negative initial reference bits are both zero, b_l(P_l−2)=s_l[1] and b_l(P_l−1)=s_l[2]. These two exact boundary terms will be essential in the reverse summation.

## 3. Half-period cancellation linearizes the borrow polynomial

Fix l, write P=P_l, M=M_l. For 0≤n<P put
    α_n=s_l[(n−2) mod3],   δ_n=s_l[(n−1) mod3]+1.
Both are 3-periodic. Comparing (2) at n and n+P, the shifted x equals x+α_n, shifted y equals y+δ_n, and c is unchanged. (The +1 in δ_n is exactly the mask-bit flip e_l(n+P)=e_l(n)+1.) Subtracting the two quadratic polynomials in F₂ cancels all common quadratic terms:
    C_{l+1}(n+P)+C_{l+1}(n)
      = α_n y+δ_n x+(α_n+δ_n)c+α_n(1+δ_n)
      = α_n b_l(n−1)+δ_n b_l(n−2)+(α_n+δ_n)C_l(n)
        +α_n e_l(n)+α_n(1+δ_n).                              (4)
For clarity, x c changes by α c; x(1+y) changes by xδ+α(1+y)+αδ; c(1+y) changes by cδ. Summing gives exactly (4). Thus an otherwise quadratic bit-carry update becomes linear after pairing its two halves.

## 4. A weighted carry-sum fold: exact constants and adjoint solve

For any weight w defined periodic of period Q=3·2^q dividing P_k, define
    F_k(w)=Σ_{0≤n<P_k} w(n) C_k(n) mod2.
Suppose k=l+1 and Q divides P=P_l, so w(n+P)=w(n); then pairing (4) directly gives F_{l+1}(w) as the sum of its right-hand side weighted by w over 0≤n<P.

Set u(n)=w(n)α_n, v(n)=w(n)δ_n, and the Q-periodic weight
    t(j)=u(j+1)+v(j+2).
The weighted b terms at n−1,n−2 can be rewritten as a whole-period weight t on b:
    Σ_{n<P} [u(n)b_l(n−1)+v(n)b_l(n−2)]
      = Σ_{j<P} t(j)b_l(j)+κ_b,
where the exact boundary correction is
    κ_b = (u(0)+v(1))*s_l[2]+v(0)*s_l[1].                    (5)
Indeed b_l(-1)=b_l(-2)=0; extending the truncated sums over j by their missing last terms adds u(P)b_l(P−1), v(P)b_l(P−2), v(P+1)b_l(P−1). Since Q divides P and (3) applies to the negative reference, these are precisely (5). In characteristic two addition cancels the unwanted terms. This is where the backward extension of the shift relation matters.

Next solve the adjoint of the linear recurrence (1). Let h_j be the period-three word (1,1,0) (for j≥0), the impulse response of the equation b(n)=b(n−1)+b(n−2)+d(n) over F₂, d=C_l+e_l. With its zero negative seeds, b_l(j)=Σ_{0≤n≤j}h_{j−n} d(n). Therefore
    Σ_{j<P} t(j)b_l(j) = Σ_{n<P} t'(n)[C_l(n)+e_l(n)],
    t'(n)=Σ_{j=n}^{P−1} t(j) h_{j−n}.                       (6)
Equivalently t' is the unique backward triangular solution
    t'(n)=t(n)+t'(n+1)+t'(n+2),   t'(P)=t'(P+1)=0.
For any finite interval, it can be solved by reversing the bit word, applying the exact doubling prefix inverse from BitParallel.md, then reversing again; or directly by right-shift doubling:
    T' = T xor (T >> 1);
    for shift=3,6,12,... less than length: T' ^= T' >> shift.
This is the polynomial-ring inverse of 1+S^{-1}+S^{-2} on the finite truncated backward interval, or equivalently the same forward identity after reversing. Python and JavaScript use these two different implementations.

**Adjoint period bound.** If 2Q≤P, t' on the finite domain 0..P−1 has period 2Q. To prove this, for n with n+2Q<P compare its defining sum (6) and the one at n+2Q. The part after n+2Q agrees since 2Q is divisible by 3. The first 2Q terms split into two blocks of length Q; they are identical by periodicity of t and h and hence cancel in F₂. Since P is divisible by 2Q, every block of length 2Q is the same. Solve the backward equation just on the last block of length 2Q with terminal zeros; its t is identical to the first block because P−2Q is a multiple of Q. This computes the repeated t' word exactly. If 2Q>P, compute the full P-length adjoint instead. Thus the new required period is at most
    Q'=min(2Q,P),
and Q' divides P (because P,Q are both 3 times powers of two).

Combining (4),(5),(6) now gives the exact fold
    F_{l+1}(w)=F_l(w')+κ,
    w'(n)=w(n)(α_n+δ_n)+t'(n),                              (7)
    κ=κ_b+Σ_{n<P} [u(n)e_l(n)+w(n)α_n(1+δ_n)+t'(n)e_l(n)].
All weights and constants are computable from the supplied w, the already known s_l, and P,M; no actual larger carry column is needed. The new weight has period Q' dividing P. Within one old period 0≤n<P=3M, e_l(n)=1 precisely in M≤n<2M. Each constant sum is thus just the parity of a repeated finite word over a full interval or a single middle interval, computable with periodic prefix counts mod2. Formula (7) is exact for arbitrary Q-periodic Boolean weights, not a sampled identity.

The only needed information other than lower carries at this fold is s_l; that pair of parity bits will have already been calculated when computing scales in increasing order.

## 5. Computing true normalized boundary parity at astronomical scales

Given k, put M=2^k,P=3M. Write
    A_k=a(P)/M,   B_k=(a(P+1)−1)/M.
They are integers by (3) and the actual modular period. Then s_k[0]=A_k mod2, s_k[1]=B_k mod2. We express them as weighted sums of C_k without computing the full orbit to P.

The response word h=(1,1,0) and equation (1) give b_k(P) and b_k(P+1) as sums through these indices. Let w_A=(1,0,1) and w_B=(1,1,0) repeated with period3. Because P≡0 mod3, the response weights at j<P are exactly w_A and w_B respectively. At j=P, C_k(P)=C_k(0)=0, e_k(P)=1. At j=P+1, C_k(P+1)=C_k(1)=0, e_k(P+1)=1 for k≥1, and 0 for k=0. Also b_k(0)=0 and b_k(1)=0 for k≥1, 1 for k=0. The two boundary terms at P,P+1 and the initial parity therefore give
    s_k[0]=F_k(w_A)+Σ_{M≤n<2M} w_A(n)+1,
    s_k[1]=F_k(w_B)+Σ_{M≤n<2M} w_B(n).                      (8)
Here C_k(0)=C_k(1)=0 follows directly from the two zero inverse seeds and a(0)=0,a(1)=1, including M=1. At k=0 the formula correctly gives (1,1,1).

Algorithm. Process k=0,1,...,K. At scale k use (8), evaluate each initial F_k with weight period Q=3, recursively applying fold (7) as long as Q divides P_{k−1}. Each resulting weight is stored only for its (not necessarily least) period Q'=min(2Q,P_{k−1}). When another fold is unavailable, compute the actual lower C word with the existing exact packed bit-lift and evaluate the remaining weighted parity directly. Every smaller s_l needed for a fold has already been computed. Store those triples, and cache direct carry words at their lower levels.

The ending direct carry level starting from top scale k is exactly floor(k/2). To see this, track Q=3·2^q. Initially q=0; when current scale is k' and q≤k'−1, the next scale is k'−1, new q=min(q+1,k'−1). For even k=2m, after m folds both current level and q are m; the next fold is unavailable. For odd k=2m+1, after m folds current level m+1 and q=m, one final fold sets level m and q=m, then stops. In either case maximum packed word length per evaluation is at most 3·2^floor(k/2), rather than 3·2^k. (The small optional direct verification of earlier levels is separate.)

With ordinary linear-time bit shifts/Boolean operations, a fold on a length-Q word uses O(log Q) such operations for the adjoint plus periodic repetition and constant parities, thus conservatively O(Q log Q) bit work. Word lengths grow geometrically along a fold chain except the final capped period, and cached direct carry lengths grow geometrically across scales. Evaluating all scales through K uses O(poly(K)·2^{floor(K/2)}) bit operations (e.g. the conservative O(K²·2^{floor(K/2)})), and O(2^{floor(K/2)}) packed bits up to constants and the list of K triples. This is sublinear in the largest actual recurrence index P_K, not merely counting abstract levels. It is not a claim that every backend realizes the same wall-time factor. The JavaScript parity implementation scans hexadecimal digits; Python uses built-in integer popcount.

## 6. True infinite valuation classes excluded by these bits

Apply the previous exact arbitrary-boundary quotient theorem to any candidate in the three registered R3.H2.R1 phase sets. Each candidate is anchored to a positive B divisible by 768 (phase zero, offsets j∈{−12,0,36}), by 196608 (phase one, offset −2), or by 12288 (phase two, offset −13), as already checked in BoundaryBridge.md. Take M=2^k the largest power of two dividing B, so B=3M u with u a positive odd integer. All relevant M≥128. Define as before X=a(B)/M, Y=(a(B+1)−1)/M, N=B/M=3u odd.

Because u is odd, B≡P_k modulo 2P_k=3·2^{k+1}, which is the proved actual recurrence period modulo 2M. Thus modulo two
    X≡A_k≡s_k[0],   Y≡B_k≡s_k[1].
The previous exact boundary result implies the following all-k parity gate:
- If s_k[0]=1, phase zero all three offsets are impossible zeros, because their exact putative roots X=0, X=ρ_{−12}(N,Y) and X=ρ_36(N,Y) are all even (the last is 4 mod8 when N odd).
- If s_k[1]=1, phase one is impossible, because it requires Y=0.
- If s_k[2]=1, phase two is impossible, because it requires X=Y xor N; an odd N means X+Y=1 mod2, which would force s_k[2]=0.

Since at least one entry of every s_k triple is one, at least one of these three phase-offset groups is excluded at EVERY permissible boundary valuation k, for all actual odd multipliers u. If s_k=(1,1,1), ALL five offsets −13,−12,−2,0,36 are rigorously nonzero for every B with exact valuation k and divisible by 3 (B=3·2^k u, u positive odd). In particular this means entire infinite arithmetic strata, not an upper bound on n. The statement does not assume each such B satisfies first-new-zero pruning: the direct exact offset tests give the nonzero values in the group. When k≥21 all five offsets indeed correspond to the registered R3 phase residue lists, so these are nonvacuous exclusions within the formal target ranges.

The newly computed exact triples through k=48 include s_k=(1,1,1) at the four high valuations k=24,27,33,34. For each of these four k, for every odd u≥1 and B=3·2^k u, all five candidate-offset terms are nonzero, including arbitrarily large indices. Lower k with all-one triples also follow from the gate but some of their B residues do not occur in the already filtered registered phase cases; the four high strata are the explicitly new relevant examples. Other valuations remain, including those for which one or two phase groups are still unexcluded. This is not a proof of all three phase hypotheses.

## 7. Independent actual execution of the original half-scale bound

ParityFold.py implements weighted folds with a bit-reversal adjoint and forward doubling inverse. ParityFold.js independently implements direct right-shift backward adjoint, separate bit and parity operations. Both use the exact packed carry generator for the much smaller bottom levels. Both computed all k=0..48, with maximum direct floor 24 and common SHA256 of [k, triple, floors] records 650a32dadd05aadd01755ce92e4cbb29b17802f3f24fc0e4d64c48d3ab696af9. Python actual wall time 4.010s including independent full-width packed boundary-bit checks through k=20. JavaScript actual folding wall time 35.404s and separate independent actual signed BigInt scalar boundary evaluation through k=24 (all 25 boundary normalized parity pairs matched), whole run 37.515s. Both EXIT0, complete output in ParityFold.log.

For k=48 the actual recurrence center P_k=3·2^48=844424930131968 is NOT traversed; the exact mathematical fold uses direct carry words only through period 3·2^24=50331648. The high parity results are exact finite evaluations of the proved algorithm, not a guess from sampling up to that huge n. The low direct comparison is an independent check, not a replacement for the fold proof. Complexity and high-valuation consequences above are all-k mathematical statements under the earlier verified recurrence facts; the list of four high all-one strata is finite explicit computation giving infinite u ranges.

Reproduce:
    python ParityFold.py 48
    node -e "$(cat ParityFold.js)" 48

No additional remote CI, no stock verification, no whole original solution. Research: dot + GPT-6.2 Sol (max), Wider, 2026-12-30.


## 8. Further strengthening: low finite-difference degree gives POLYNOMIAL time in k

The preceding half-scale bound is correct but not optimal. The folded weights have special algebraic structure; their least suitable dyadic periods need not grow exponentially. We now prove a polynomial-in-scale algorithm, with a small implementation change and explicit handling of the periodic adjoint boundary.

Let σ denote the forward shift n↦n+1 on bilateral Boolean weight words, and Δ=1+σ³, the characteristic-two finite difference across three phases. The original weights w_A,w_B have period three, hence Δw=0. We claim that after d nonterminal folds the current weight w satisfies
    Δ^{d+1} w=0.                                               (9)
Here the weight is regarded as a genuinely periodic word on all integer n, not merely the finite truncation. A translate of such a word has the same property since shifts commute. Multiplication by any 3-periodic mask f also commutes with Δ exactly: Δ(fw)=fw+(σ³f)(σ³w)=f(w+σ³w)=fΔw. Addition preserves annihilation as well. Consequently if (9) holds for w, it also holds for u,v,t from §4 and for w(α+δ).

To control the adjoint t', we must ensure the finite terminal equations really extend to a periodic equation, not just implicitly wrap. For this stronger algorithm perform a fold only if 2Q divides P=P_l (equivalently 2Q≤P for the dyadic period forms). Thus t' is computed on a complete tail block of length 2Q and extended with that period, as in §4. Both of its first two entries are zero:
- t'(0)=Σ_{j=0}^{2Q−1} t(j)h_j consists of two identical Q-length sums, which cancel in F₂.
- t'(1)=Σ_{j=1}^{2Q−1} t(j)h_{j−1}. Extend the sum at j=0 by the zero term h_{−1}=h_2=0 of the period-three impulse pattern. Now it too is exactly two identical Q-length sums, canceling in F₂.
Hence t'(2Q)=t'(0)=0 and t'(2Q+1)=t'(1)=0 agree with the finite solver's imposed terminal zeros. The relation
    (1+σ+σ²)t'=t
therefore holds over the truly periodic extension, including both wrap positions. Multiplying it by (1+σ) gives
    Δ t' = (1+σ)t.                                             (10)
Use (9) on t, then (10) proves Δ^{d+2}t'=0. The next folded weight w'=w(α+δ)+t' consequently satisfies Δ^{d+2}w'=0. This establishes (9) for the next depth. Unlike the earlier half-scale implementation, we deliberately do NOT fold when Q=P: then 2Q>P and the finite terminal solution need not have zero wrap values. Stopping there is harmless for the new complexity bound and avoids any unjustified periodic adjoint equation.

In F₂, for each power of two R,
    Δ^R=(1+σ³)^R=1+σ^{3R}.
Choose the smallest power of two R≥d+1. From (9), Δ^R w=0, so the actual weight is periodic with period 3R. In particular 3R<6(d+1) except the equality R=1 boundary convention, and this is O(d+1), not exponential in d. The computed next word is initially represented on a period 2Q (also three times a power of two). Test exact equality of its two halves; whenever they are identical, halve the stored period and repeat. This is mathematically valid for the periodic word and will find a suitable period at most 3R, because these candidate periods are ordered by divisibility. It does not assert minimal among unrelated non-3-dyadic periods. The code checks the guaranteed bound at every successful fold, and independently asserts the two adjoint wrap bits are zero.

The next fold lowers the current scale k' by one. Stop when 2Q>P_{k'−1}, when k'=0, or when the current weight is zero (then its weighted carry sum vanishes). At the first stop condition, the entire direct carry word needed at the current level is P_{k'}=2P_{k'−1}<4Q. Because d≤k and Q=O(d+1), this direct word length is O(k+1). Thus both the direct carry base and the maximum temporary weight word lengths are only linear in the requested scale k, and the direct carry level is O(log(k+1)), rather than floor(k/2). This is a theoretical bound for arbitrary k, not an observed compression rate.

Complexity: each fold at period Q=O(k) uses a logarithmic number of shifts, bitwise operations/reversal and the exact halving comparisons; with linear-time packed bit operations this is O(k log(k+1)) bit work, plus polynomial-size arithmetic for the scale P,M (each exact integer has O(k) bits), which only affects the periodic count constants and stop comparison. There are at most k folds per weight and two weights per scale. Across every k≤K the total complexity is polynomial in K. A conservative bound using ordinary long-integer division for the periodic counts and checking each compressed word is O(K^4 polylog(K+1)) bit time; if quotient/remainder by the small dyadic period is treated with its usual cheaper implementation the packed word work alone is O(K^3 log(K+1)). We do not claim a backend-independent constant or the sharper bound for arbitrary nonoptimized integer arithmetic. Aside from output, the stored direct carry words have geometric total length O(K), the temporary word O(K) bits and giant scale integers only O(K) bits; recording K triples/levels uses O(K log(K+1)) bits. In particular this is polylogarithmic in the astronomical target index 3·2^K, not a prefix scan.

## 9. Independent exact polynomial algorithm and many infinite valuation families

ParityPoly.py and ParityPoly.js implement the strict fold-stop and exact half-word period minimization. Python uses the reversal adjoint, JavaScript independently uses the backward right-shift adjoint. Crucially the latter uses BigInt for all giant M,P and the quotient/remainder/parity of periodic interval counts; small word lengths remain Number only after taking the exact remainder. The first experimental JavaScript run mistakenly used Number for those counts above 2^53, disagreed with Python at high scales (117 versus 109 purported all-one scales), and is NOT accepted as a result. Its raw source/log are preserved separately (ParityPolyUnsafe.js, ParityPolyUnsafe.log), with that defect. In the corrected code `prefParity` divides the BigInt interval endpoint by BigInt(Q) and takes the quotient parity exactly; `weighted` uses BigInt M=1<<l, P=3M, BigInt divisibility tests and middle-interval endpoints; the top-scale formula also uses BigInt M. The bounded small weight word lengths (and the genuine k≤24 literal-check indices) alone are Numbers. The corrected code is the only independently verified version below. This avoids conflating an algorithm proof with an unchecked numeric implementation.

Both implementations evaluate the full 0..512 triples with the dynamic period compression and compare earlier literal boundaries exactly as in the uncompressed algorithm. The giant indices themselves are never traversed. Both corrected runs EXIT0 with identical all-513-record SHA256 950f267690d4a55a05e2191587689432cfc5e3f65c518aed2f5eaabf3b410b65 and identical complete phase strings; their first 49 results agree exactly with the previously verified half-scale outputs. Python internal time 4.685s (includes optional lower full-width packed verification through k20), corrected JavaScript 14.867s folding and 16.552s overall including the independent signed literal check of all 25 dyadic boundaries through k24. Maximum actual direct floor = 10 (period 3072), max compressed weight exponent q = 9 (period 1536); the giant initial scale is never expanded. For the 492 scales k=21..512, the parity triples consist of 131 with only phase 0 excluded, 138 with only phase 1 excluded, 114 with only phase 2 excluded, and 109 with all three excluded. Equivalently the phase exclusion counts are 240,247,223. The complete list of 109 high all-one valuation scales is in the identical successful logs; each gives all five offsets nonzero at B=3·2^k u for EVERY positive odd u, an infinite arithmetic stratum of genuine candidate indices. The closed parity gate of §6 proves these infinite subclasses plus at least one group excluded for every permissible valuation k, including those not evaluated. This is a genuine exact structural asymptotic improvement and explicit infinite subclasses; it does not assert that every k has an all-one triple or that the other two possible phase groups cannot contain an original new zero.

Reproduce the corrected polynomial computation:
    python ParityPoly.py 512
    node -e "$(cat ParityPoly.js)" 512


Independent Root audit: a third exact BigInt implementation, independently using the strict `2Q>P` stop (not either frozen program), evaluated all 129 triples through k=128. They agreed individually with the full corrected output, with max direct floor 8 and maximum compressed weight word length 384; the 21 all-one levels in k=21..128 are 24, 27, 33, 34, 57, 66, 70, 71, 72, 77, 79, 82, 89, 91, 97, 102, 105, 109, 113, 115, 120. Root also verified complete corrected 513-triple agreement, first 49 versus the weaker fold, and exact high-scale histogram 1:131, 2:138, 4:114, 7:109. Root's audit is independently reported, not falsely embedded in the two original raw logs.
