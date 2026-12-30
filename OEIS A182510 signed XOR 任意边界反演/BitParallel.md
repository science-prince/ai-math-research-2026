# Exact bit-parallel, period-aware sieve for the signed XOR recurrence A182510

## Scope and attribution
This is an independently derived exact computational algebra algorithm, not the proof of OeisA182510.conjecture1 that only eight integers a(n) are zero. It also is not a stock or Mathlib checker result. It is a separate algorithmic contribution supplementing the boundary inverse already archived under personal PR #465 on this same problem.

The actual sequence is the official signed recurrence a(0)=0, a(1)=1, a(n+2)=(a(n+1) xor (n+2))−a(n), from OEIS A182510 (Alex Ratushnyak), formal-conjectures source at 9097e2f blob 63a642857837b5746b16043dce09c8d1a48ce53d. Use the original signed Int.xor semantics, with infinite two's complement and no machine-word overflow. The original period/gain ideas are credited to @marcusbuffett R1 and @MrSeizy R2, the original R3 sieve @Interne52105110 and first-new-zero reduction @billylubanski R3.H2.R1. The last exact registered parent is blob 494eba385d445a4398d3d759332610b645aec175. We use the genuine proved period 3·2^k for a(n) mod 2^k (see previous BoundaryBridge.md §1 and upstream R1/R2). No assertion of priority over all unpublished or unindexed algorithms.

## 1. Exact change of coordinates: subtractor carry words

It is convenient to use the recurrence target index n (rather than n+2). The uniquely reversible bilateral extension gives a(−2)=a(−1)=0, because a(−1)=(a(0) xor 1)−a(1)=0 and a(−2)=(a(−1) xor 0)−a(0)=0. Starting at indices −2,−1 with these zeros and applying the actual masks 0,1,2,... produces exactly a(0)=0 and a(1)=1, hence the original entire nonnegative sequence. This is the only initialization used below.

For each k≥0 set M=2^k and let r_k(n) be the Euclidean remainder of a(n) mod M. With the nonnegative remainder convention even for negative a(n), define
    u_k(n)=(r_k(n−1) xor (n mod M))−r_k(n−2).
Then r_k(n)=u_k(n) mod M by the signed bit split in upstream ZeroReturn.splitBits. Both components of the subtraction lie in [0,M−1], so u_k(n) lies in [−(M−1),M−1]. Define the BORROW bit
    C_k(n) = (r_k(n)−u_k(n))/M ∈ {0,1}.                        (1)
In particular C_k is 1 when the low subtraction underflows (u_k<0), 0 otherwise. The sign is deliberate; the normalized signed carry would be −C_k. At k=0, M=1, all r_0 and C_0 are identically zero.

Write b_k(n)=bit k of a(n), i.e. r_{k+1}(n)=r_k(n)+M b_k(n), and e_k(n)=bit k of n. This definition includes negative a(n) by Euclidean two's-complement bits. For n≥0 let
    x=b_k(n−2), y=b_k(n−1) xor e_k(n), c=C_k(n).
Split the new low XOR at M. The new high-bit integer before reduction mod2 is exactly
    t = y−x−c.                                                 (2)
To show this, substitute r_{k+1}(n−1) and r_{k+1}(n−2) into the subtraction, use the XOR bit split, and replace its lower part u_k(n) by r_k(n)−M c using (1). Thus b_k(n)=t mod2 and
    C_{k+1}(n)=(b_k(n)−t)/2.
Since t∈{−2,−1,0,1}, this is 1 iff t<0. Equivalently in Boolean arithmetic, when y=0 the new borrow is x OR c, and when y=1 it is x AND c. The exact relations are therefore
    b_k(n)=b_k(n−1) xor b_k(n−2) xor e_k(n) xor C_k(n),         (3)
    C_{k+1}(n)=(x AND c) OR (x AND NOT y) OR (c AND NOT y).      (4)
The three-term expression (4) is equivalently (x AND c) OR ((x OR c) AND NOT y). This proves both the linear bit recurrence and the integer borrow lift with all signs handled; it is not a heuristic Boolean approximation.

## 2. Parallel XOR-prefix inversion in a truncated binary word

Represent the bit column v(n), 0≤n<L, by the nonnegative packed integer V=Σ v(n)2^n. Equivalently this is the polynomial v in F₂[S]/(S^L); XOR is addition and multiplication by S is a one-bit left shift truncated to L bits. Let C,E,B denote the packed columns of the old borrow C_k, the known index bit e_k, and the desired bit b_k respectively. Since a(−1)=a(−2)=0, the missing predecessor bits of b_k are both zero. Equation (3) becomes the exact triangular equation
    (1+S+S²) B = D,    D=C xor E.
Multiplying by 1+S gives
    (1+S³) B=(1+S)D.
Indeed (1+S)(1+S+S²)=1+S³ over F₂. The inverse of 1+S³ in the truncated polynomial ring is the finite geometric sum of powers of S³; factors (1+S^{3·2^j}) multiply to all powers S^{3ℓ} for 0≤ℓ<2^J. Once 3·2^J≥L these cover the needed terms and all higher powers vanish. Thus the exact packed inversion is the following doubling algorithm (all shifts truncated to L bits):
    D = C xor E
    B = D xor (D << 1)
    s = 3
    while s < L:
        B = B xor (B << s)
        s = 2*s
This computes B directly, without traversing n sequentially and without using unknown higher bits. Every intermediate value is reduced by the L-bit mask. The result is the unique solution of (3) on the finite prefix because its coefficient on b_k(n) is one.

Now put X=(B<<2), Y=(B<<1) xor E, with missing predecessor bits zero. Let every operation be restricted to the prefix mask. Formula (4) gives the next packed borrow word:
    C_new = (X AND C) OR ((X OR C) AND NOT Y).
The independently implemented JavaScript version uses the three pair terms rather than the grouped expression. Start C_0=0. Induction in k proves that all computed B columns are the exact low bits of the genuine signed integer sequence. To track the indices where a(n)≡0 mod2^k, maintain a packed indicator Z (start all ones for k=0) and replace Z by Z AND NOT B at each layer. This avoids constructing each a(n).

The known index word E_k consists of alternating runs of M zeros and M ones, truncated to length L. The Python engine doubles the basic word ((2^M−1)<<M) by concatenation. The independent JavaScript engine uses the geometric-series identity
    ((2^{2Mq}−1)/(2^M+1)) << M
for q full runs before truncation. Both are exact integer expressions.

## 3. Period-aware prefix lengths and global modular residues

By the established period, r_k(n+3M)=r_k(n) for every natural n. The signed modular recurrence is invertible given two consecutive states, and shifting by 3M leaves all masks modulo M unchanged. Therefore the congruent shifted states at 0 and 1 extend backwards to −1 and −2 by inversion (indeed to every bilateral index). This justifies using the same period in (1) even at target n=0,1. Since n mod M has the same period, the formula (1) makes C_k periodic with period 3M as well. The same is true of the zero indicator Z_k for divisibility by M. The bit b_k is periodic with period 6M, because it is determined by a(n) mod 2M.

Consequently it is unnecessary to materialize an enormous prefix at the very lowest bit planes. For a requested prefix length L=N+1 store C_k,Z_k only through L_k=min(L,3·2^k). When L_k is a complete period, extend to the next required length L_{k+1}=min(L,2 L_k) by repeating that period (at most twice here); then perform the exact packed step of §2 on this length. If truncation has already occurred at L, the extension is the identity. Initially C_0=0 and Z_0=all ones on min(L,3). Repeated low-word concatenation is exact by their periods, and induction gives the same stored prefix as the full-width algorithm. This also yields a complete period of the congruence zero set whenever L is the full period.

The full-width and period-aware algorithms use only O(log L) packed shifts/XOR/AND per bit plane, and O(L) stored bits up to constant factors; temporary shifts may have up to roughly twice the packed length. With ordinary linear-time big-int Boolean operations the worst bound grows as O(W L log L) bit operations for W bit planes, with the earlier geometric period lengths contributing much less. This is not an asserted asymptotic win over all scalar implementations; speed depends on backend, prefix size and popcount implementation. It gives a structured exact word certificate and exploits arbitrary-width bit parallelism.

## 4. Exact finite integer exclusion and safe early termination

For n≥2 rewrite the original recurrence
    a(n)=a(n−1)−a(n−2)+δ_n,
    δ_n=(a(n−1) xor n)−a(n−1).
The signed identity δ_n=n−2*(a(n−1) & n) gives |δ_n|≤n for all possibly negative a(n). The homogeneous recurrence h_n=h_{n−1}−h_{n−2} has period six; its response to a unit forcing impulse is 1,1,0,−1,−1,0, repeated, and the initial homogeneous state (0,1) has |h_n|≤1. By linear superposition (or direct induction on the response formula), |a(n)|≤1+Σ_{i=2}^n i=n(n+1)/2 for n≥1, also true for n=0. Thus once 2^W>N(N+1)/2, a genuine term on 0≤n≤N is zero if and only if its low W bits are all zero. This is a sufficient absolute bound, not an appeal to wraparound.

There is also a stronger safe stopping test for this particular conjecture. Verify directly the eight known zeros [0,6,11,23,36,42,48,54] in the first 55 terms (or those in the chosen prefix). At any precision k for which the stored zero indicator now covers the full requested prefix and its SET OF INDICES exactly equals those checked known zeros, the original signed integer zero set is exactly that set: any integer zero is congruent to zero at every precision, and every surviving listed element is already proved zero by the literal short check. No magnitude bound is needed for this early termination. It is not an asymptotic stabilization argument; it certifies only the chosen finite prefix.

## 5. Reproducible actually executed verification

- BitParallelRaw.py: original full-prefix implementation, no period optimization. BitParallel.py: period-aware implementation. BitParallel.js: independent BigInt implementation (different E formula, three-pair borrow expression). Both support audit and literal verify modes. The generic snippet of displayed positions is capped at 200 for very large candidate sets; its exact count and trace remain available, and all actually reported integer zero sets have only eight entries. The separate GlobalSieve programs print the entire modular residue list without that cap. Every actual signed comparison uses arbitrary signed Python/BigInt, no fixed-width machine truncation. Only GlobalSieve.js intentionally computes residues modulo 2^w; widths ≤29, mask/subtraction fit exact JavaScript integer range and bitwise operations modulo selected power of two.
- BitParallel.log preserves the actual stdout and exit statuses.

Actual audit: n=0..10000, 16 computed bit planes. Both engines compare every B, C and Z word against a genuinely literal signed recurrence, with carry recomputed directly by (1). All agree exactly. Both EXIT0, trace SHA256 2e54734b137d1aceda56e84f1aad0252847ad6965946b1263733628c280eaf75. Root additionally performed an independent 20-layer bit/borrow/zero-word check for n=0..20000 against literal signed BigInt, all matched.

Actual benchmark: n=0..2,000,000, stops after 26 bits. Both traces SHA256 0342907ca4c4d3e738d87deea77c052e5ebb9662f0dae3c5f282280e7061d6d2, both literal verifies EXIT0. Recorded internal wall times:
- Python period-aware packed sieve 0.0324s; direct scalar literal 0.2543s in that run.
- JavaScript BigInt packed sieve 323ms; direct signed scalar 81ms in that run.
Thus we report backend-dependent speed, not a universal acceleration.

Larger actual finite integer zero exclusion n=0..268,435,456 (=2^28):
- Python raw full-prefix 56 bits: 137.51s, actual EXIT0, exact zeros [0,6,11,23,36,42,48,54], using the magnitude bound.
- Python period-aware packed: 34 bits sufficient by safe early stop, 27.86s, actual EXIT0, same zeros, trace SHA256 5a8d1099b83651743a2dcdbdc6decc796091d65c25c06fb43b52d77eb85a2cf8.
- LiteralLarge.js independent signed unlimited BigInt directly iterates every index; 14.187s, actual EXIT0, same eight zeros. This independent scalar run is faster than Python packed for the large case; it remains a useful check rather than being claimed slower.
All finite runs used one local free CPU environment, no remote paid resources, no Lean/stock proof. There is no claim about later n.

## 6. Complete unbounded-in-index modular sieve example

GlobalSieve.py applies the period-aware packed lift to the full period at precision w, with no early stopping; GlobalSieve.js independently iterates the scalar modular recurrence (explicit modulus, no claim about original signed integers). Each directly enumerates every residue with a(n)≡0 mod2^w in one complete period. The prior periodicity theorem then applies this finite congruence sieve to every nonnegative index, independent of the finite-prefix magnitude bound.

At w=26 both exact engines completed period 3·2^26=201,326,592. Python packed wall time 3.420s, JavaScript scalar modular 356ms. Both actual EXIT0, complete sorted list of 166 residue classes agrees, SHA256 ac3ecb1740e5eece84978b16b3bc07f1966c6a5ffec18f56de08a4bcb28ff093. Intersecting those same residues with the three existing R3.H2.R1 phase classes (their moduli divide this period) leaves respectively 22,10,24 classes, shared digest dcfc79c59b39876981a09ab5ba4f2dd3e94fb8f82cf3d3ae32bb39295498cfdb. The complete lists are in the actual log. Thus any actual zero satisfying one of those phase predicates must fall into the corresponding narrower classes; no root is excluded solely because it survives this modular test.

This is evidence and an exact possible further application of the algorithm, not an independently counted finite-sieve stage nor a re-claim of the earlier 50/16-class reductions. None of the three universal phase exclusions follows from this finite congruence precision alone.

## Reproduction commands
    python BitParallel.py 10000 32 audit
    node -e "$(cat BitParallel.js)" 10000 32 audit
    python BitParallel.py 2000000 44 verify
    node -e "$(cat BitParallel.js)" 2000000 44 verify
    python BitParallelRaw.py 268435456
    python BitParallel.py 268435456
    node -e "$(cat LiteralLarge.js)" 268435456
    python GlobalSieve.py 26
    node -e "$(cat GlobalSieve.js)" 26

Research: dot + GPT-6.2 Sol (max), Wider, 2026-12-30.
