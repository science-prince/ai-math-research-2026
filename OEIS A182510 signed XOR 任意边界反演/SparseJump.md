# Three boundary offset tests share one sparse integer target

2026-12-31, dot + GPT-6.2 Sol (max), Wider. Exact local reductions of offsets −2, −13, and +36 on the original signed recurrence. This does not prove their absence at every actual boundary, solve any whole registered leaf, or claim a Lean/stock result.

## Signed boundary setup

Let M=2^k>=128, B=3Mu for a positive odd u, and N=B/M=3u odd. On the bilateral extension of the original trajectory, put W_j=(a(B+j)−a(j))/M. The dyadic period P_k=3M gives integral W_j, including for negative j; all B+j in this window with j>=−13 are positive. The small reference values, independently obtained by the two directions of the original recurrence, are:

    j = −13,−12,...,−1:  0,0,−11,3,−1,4,−2,0,−3,1,−1,0,0
    j = 0,1,...,38:      0,1,3,−1,−8,−2,0,9,1,−1,−12,0,24,21,3,−9,−28,−2,
                          8,29,1,−9,−32,0,56,33,3,−9,−24,−2,−8,−23,−47,7,
                          84,112,0,−75,−109

Each has absolute value <128, and all i between −13 and 38 have |i|<M. Thus the exact quotient recurrence of BoundaryBridge.md uses the positive-target maps
    F0(z)=z XOR N,       F1(z)=((z−1) XOR N)+1=−((-z) XOR N)
and the negative-target maps
    G0(z)=(z XOR (N−1))+1,       G1(z)=(z−1) XOR (N−1).
The subscript is 1 exactly when the incoming reference term a(i−1) is negative. Both F maps are involutions, and G0 and G1 are inverse to each other on all signed integers. These identities follow by double XOR cancellation and z−1=~(−z). The old exact −2 and −13 local equivalences are credited in BoundaryBridge.md; the sparse target reduction and the extended strand below go beyond those equivalences.

If successive maps at indices i+2,i+3 are U,V, then
    W_(i+3)=V(U(W_(i+1))−W_i)−W_(i+1).
If V is inverse to U, injectivity gives W_(i+3)=0 iff W_i=0. If U=F0,V=F1, then
    W_i=0 iff W_(i+3)=D_N(W_(i+1)),
where
    D_N(z)=F1(F0(z))−z = (((z XOR N)−1) XOR N)+1−z.
The reversed formula at i is
    W_(i−3)=U(V(W_(i−1))−W_i)−W_(i−1)
for U at i−1 and V at i. In particular the order U=F1,V=F0 also gives W_i=0 iff W_(i−3)=D_N(W_(i−1)). These are exact equalities with no no-borrow or machine-width assumption.

## Three exact reductions on true normalized states

**Offset −2.** In the jump −2→1 the maps at 0,1 are F0,F0, so W_−2=0 iff W_1=0. In 1→4 the maps at 3,4 are F0,F1. Hence
    a(B−2)=0 iff W_4=D_N(W_2).

**Offset −13.** In the four jumps starting at −13,−10,−7,−4 the map pairs are (G0,G1),(G1,G0),(G0,G1),(G1,G0). Thus W_−13=0 iff W_−1=0. In the jumps starting at −1,2,5,8,11,14,17,20,23,26,29,32 the positive map pairs are all repetitions, with repeated subscripts 0,1,0,1,0,1,0,1,0,1,1,0 respectively. This gives the exact strand
    W_−13=0 iff W_j=0 for each j in {−10,−7,−4,−1,2,5,8,11,14,17,20,23,26,29,32,35}.
In the jump 35→38 the incoming reference terms a(36)=0 and a(37)=−75 give F0,F1. Therefore
    a(B−13)=0 iff W_38=D_N(W_36).

**Offset +36.** The repeated pairs in the forward jumps starting at 24,27,30,33 have subscripts 0,1,1,0. Thus W_36=0 iff W_24=0, i.e. a(B+36)=0 iff a(B+24)=56 exactly. Across the reverse jump 24→21 the maps at 23,24 are F1,F0, since a(22)=−32 and a(23)=0. Therefore
    a(B+36)=0 iff W_21=D_N(W_23).
As a separate sharpening of the earlier magnitude bound, W_24=0 requires |W_0|<=16N: the homogeneous period-six recurrence has W_24^{hom}=W_0 and the 23 forcing steps from 2 to 24 have precisely 16 nonzero impulse weights, each of magnitude 1. A forcing F_i(z)−z=N−2((z−f_i) AND N) has magnitude <=N. Thus a true zero at B+36 implies |a(B)|<=16B, versus the previous bound 24B.

## Exact sparse image of the jump

Set w=z XOR N. If w=0 then z=N, and D_N(z)=−2N since (−1) XOR N=−N−1. If w is nonzero, let r=v2(|w|), q=N mod 2^r, b=bit_r(N). For either positive or negative w, the Euclidean low (r+1)-bit residues of w,w−1 are 2^r,2^r−1, with identical upper quotients. XOR of both by N cancels their high parts; the ordinary difference (w XOR N)−((w−1) XOR N) is 1+2q−b·2^(r+1). Hence
    D_N(z)=d_r:=−2(N mod 2^r)+2^(r+1)bit_r(N).             (1)
The value −2N for w=0 is also d_r for every r beyond the mask's bit length. Every r>=0 occurs for signed z, for example take w=2^r and z=w XOR N, so the image is exactly the distinct d_r.

Write b_r=bit_r(N), filling the high unused bits with zero. Then d_0=2 and
    d_(r+1)−d_r=2^(r+2)(b_(r+1)−b_r).
It follows that each constant binary run gives one constant target, and every bit transition gives a genuinely different target: in any intervening finite nonempty sum of changes, the largest nonzero power of two exceeds the sum of all smaller powers. The image cardinality is exactly 1+popcount(N XOR floor(N/2)), counting the leading transition to zero. As N is odd, all these targets have valuation exactly 1: d_0=2, and for r>=1 the low q is odd and the second term is divisible by 4, so d_r≡2 mod4. In (1) each |d_r|<=2N: if b=0 this is immediate, and if b=1 then 0<d_r=2(2^r−q)<=2N.

Consequently each original candidate imposes a sparse **integer** target on an actual neighbor, not just a residue:

| Candidate zero | Required sparse register | Magnitude at most | Valuation exactly |
|---|---|---:|---:|
| a(B−2) | a(B+4)+8 ∈ M·image(D_N) | 2B | k+1 |
| a(B−13) | a(B+38)+109 ∈ M·image(D_N) | 2B | k+1 |
| a(B+36) | a(B+21)+9 ∈ M·image(D_N) | 2B | k+1 |

Membership alone is necessary; the full equivalences require D_N at the specified other register. A positive Mersenne mask N=2^t−1 uses only the two values 2 and −2N, so these three sparse registers can only be 2M or −2B. For actual boundaries N=3u, the Mersenne parameter t is even. This is separate from the three possible W_0 roots in RunLift.md.

## Checks and limitations

- SparseJumpAudit.py independently executes the signed quotient maps with its own reference calculation. It checks 12,000 arbitrary synthetic boundaries, 10,500 forced synthetic witnesses across the three offsets, and exactly enumerates the image for all positive odd masks below 1024 (349,526 probes). It never treats a synthetic witness as a true orbit.
- SparseJumpAudit.js directly iterates the original signed BigInt trajectory, examines 224 genuine boundaries B=3·2^k u at k=7..13 and odd u<64, with 6,272 literal probes through 1,548,326, and checks 3,584 strand equivalences. It additionally tests 640 large signed Mersenne jump cases with a separate bit implementation. No tested true sample hit these three sparse registers; the absence in that small finite audit is not a universal conclusion or claimed as a new largest prefix.
- For true global nonvanishing one must now show these sparse exact comparisons fail at every remaining actual k,u. This packet yields precise necessary size/valuation/image conditions and equivalences, not that missing proof.
