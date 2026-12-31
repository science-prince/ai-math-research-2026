# Exact constant-target layers and signed quotient transfer

2026-12-31, dot + GPT-6.2 Sol (max), Wider. Corollaries of SparseJump.md and a signed adaptive route for the surviving phases. These are comparison reductions and exact transport, not additional exclusions or a solution of the conjecture.

## 1. Which binary run gives the target 2?

For N odd let t=v2(N+1), the length of the bottom run of 1 bits. In the signed jump image formula from SparseJump.md, the first constant run of d_r is exactly 0<=r<t and its value is d_0=2. Later runs give new distinct values. Thus
    D_N(z)=2 iff (z XOR N) is not divisible by 2^t
             iff z is not congruent to −1 modulo 2^t.
This includes the w=z XOR N=0 case on the non-2 side (its value is −2N). More generally, if a finite bit run of N occupies bit indices [a,b], its jump value is selected precisely by z≡N (mod 2^a) but z≠N (mod 2^(b+1)); the final zero run is selected by z≡N modulo 2^a. If N is Mersenne, this reduces to the explicit two-way comparison 2 versus −2N.

For every positive odd multiplier u, B=3·2^k u has exact valuation k and shift odd modulo P_(k+1). Thus every W_j has parity s_k[j mod3], since the earlier half-period identity applies to the bilateral reference j even when j<0. N=3u is odd. When the auxiliary W register in a sparse jump is even, w=W XOR N is odd, and D_N(W)=2 exactly for every such u.

| One-hot s_k | Candidate | Auxiliary register, even by the same true phase parity | Exact criterion, for every positive odd u |
|---|---|---|---|
| (1,0,0) | a(B−2)=0 | W_2, phase 2 | a(B+4)=2·2^k−8 |
| (0,1,0) | a(B−13)=0 | W_36, phase 0 | a(B+38)=2·2^k−109 |
| (0,1,0) | a(B+36)=0 | W_23, phase 2 | a(B+21)=2·2^k−9 |

Both directions follow from the signed sparse-jump equivalences. The named candidates are still possible at the previous parity gate; the constant comparisons have not been excluded by this result. Since M=2^k>=128, these constants are strictly positive: a nonpositive actual neighbor of the specified form would exclude the corresponding candidate immediately. In the frozen independent parity word for k=21..512 there are exactly 131 triples (1,0,0), 138 (0,1,0), 114 (0,0,1), and 109 (1,1,1). The first two types therefore give 131+2·138=407 exact valuation-offset comparisons, each holding uniformly over the infinite odd multipliers. No solver is claimed for any of the 407 comparisons.

## 2. Exact collisions (synthetic conditions unless the actual state realizes them)

Writing X=W_0 and Y=W_1:
- +36 and either 0 or −12 cannot coexist at the same B: the +36 root is 4 mod8, the −12 root is either 0 or 2 mod4, and offset 0 requires X=0.
- Offsets −2 and −13 both vanish exactly at X=N,Y=0 (true phase-one requires Y=0; phase two requires X=Y XOR N).
- Offsets 0 and −13 both vanish exactly at X=0,Y=N.
- Offsets −12 and −13 both vanish exactly at X=2N,Y=(2N XOR N). Indeed phase two forces W_−1=0. Then W_−2=N−X and W_−3=G0(N−X)=(N−X) XOR (N−1)+1, with the last addition done after XOR. The alternating inverse negative-map pairs of BoundaryBridge.md give W_−12=0 iff W_−3=0. Its solution is N−X=(−1) XOR (N−1)=−N, so X=2N; Y follows and all implications reverse.
- The only way any three of the five offsets can vanish is the triple −12,−2,0 at X=Y=0. In fact Y=0 and −12 imply X=0 by the earlier negative-root formula, and each case involving −13 with another offset excludes a third by the displayed roots/valuations. If +36 and −13 both vanish, Y=X XOR N must be odd since X is 4 mod8, so −2 is absent. The case +36 with −2 cannot include any of the other three.
- For N=2^t−1 with t>=3, the +36 and −13 collision is uniquely X=4N+8,Y=5N. Put L=N+1. The +36 root is 4 mod L, and phase two gives Y=X XOR N≡L−5 (mod L). The exact Mersenne formula then selects X=4+4L, hence Y=4L+(L−5)=5N. The two displayed values conversely pass the exact tests.

These collision conditions are local restrictions on actual registers, not construction of a new true zero; for that the origin trajectory would have to realize those values.

## 3. Exact integer attack on the remaining Q=1 comparisons

All three constant tests in §1 are equivalent to Q_n=floor(a(n)/M)=1 at the prescribed index n (B+4,B+38,B+21 respectively): a(n) modulo M is the corresponding negative reference value modulo M, and that reference has magnitude less than M. Let R=2^r>N, so in the entire prefix through each of these indices the high mask m_i=floor(i/M) satisfies 0<=m_i<R. Split Q_i=q_i+R H_i with Euclidean 0<=q_i<R. From the exact quotient recurrence,
    low_i=(q_(i−1) XOR m_i) − q_(i−2) − C_k(i),
    d_i=[low_i<0], q_i=low_i+R d_i,
    H_i=H_(i−1)−H_(i−2)−d_i.
The low integer is in [−R,R−1], so d_i is precisely a Boolean subtract-borrow including the endpoints. Initial H_−2,H_−1 are zero. Thus Q_n=1 iff both q_n=1 and the exact signed impulse count H_n=0, not merely H_n congruent zero at a chosen modulus. This is the high-quotient version of the binary carry score model credited in the official alternative R3.H2.R2. Here it is applied only to three exact constant targets and retained jointly with q_n=1.

The h=(1,1,0,−1,−1,0) response gives
    H_(i+6)−H_i=d_(i+3)+d_(i+2)−d_(i+6)−d_(i+5),
so this difference has absolute value at most 2 wherever the same R encloses the high masks. A single signed sample of sufficient magnitude excludes H=0 at all nearby positions in its six-phase class, even if their low transducer outputs are not sampled. More generally a block of carry word acts on finite low state (q_(i−2),q_(i−1)), and simultaneously on integer H state by the fixed homogeneous matrix power plus a signed displacement computed from the output d word. Concatenation composes these affine integer displacements exactly. The stateful chunk recursion in AdaptiveTransfer.md therefore also computes the genuine signed obstruction without large-integer origin replays, subject to the same unresolved complexity growth as the finite-signature recursion.

This separates the attack into determining a small-residue condition and bounding a genuine signed carry imbalance (an upper bound on the term does not exclude Q=1). No uniform sign or nonzero bound for that imbalance at the remaining actual boundary classes is proved here.

## Reproduction audit

Run `python3 ConstantTargetsAudit.py` with the frozen ParityPoly.log in this directory. It exactly recounts the 513-triple data, checks 10,000 signed bottom-run instances and 20,000 compatible synthetic boundary pairs, 30,360 direct collision checks, and 2,500 arbitrary carry sequences against the quotient-cocycle identity and six-step bound. These are finite checks of the proofs, not additional true orbit sweeps.
