# True higher digits at 95 boundary pairs: new infinite congruence strata

2026-12-31, dot + GPT-6.2 Sol (max), Wider. This extends the December 30 parity gate, not its finite parity table. The exact original conjecture and R3.H2.R1.H1/H2/H3 remain open. No Lean or stock acceptance, no official submission. Archive for reproduction is under the existing personal research PR #465. The period and bit-splitting lemmas are credited as in BoundaryBridge.md and ParityFold.md.

## 1. Why scanning finitely many residues gives the stated infinite subsets

Write P_l=3·2^l. The established dyadic period is a(n+P_l)≡a(n) modulo 2^l. It extends from n>=0 to the bilateral orbit by invertibility of two consecutive values and equality of the low masks in reverse. For k>=25, B=3·2^k u with u positive odd, M=2^k, the normalized X=a(B)/M, Y=(a(B+1)−1)/M are integers. Since the bilateral reference a(j)=0 at each j in J=(-13,−12,−2,0,36), every a(B+j) is divisible by M. For a fixed k and r>=1, if u and u' are congruent modulo 2^r, then both actual indices B+j and B'+j differ by a multiple of P_(k+r). Therefore W_j=a(B+j)/M has the same residue modulo 2^r for every positive odd u in that class. A nonzero residue thus excludes true a(B+j)=0 at every member of that infinite arithmetic progression, not just at the tested index.

For X use the corresponding high digits of a(B), and for Y use those of a(B+1) itself: its Euclidean low residue is 1, so subtracting 1 does not alter any bit at index k or above. This remains true for negative values. The literal engine computes low residues of a(B+j) directly and checks low-k divisibility. The packed engine computes X,Y first and then the five modular W_j using the small bilateral quotient recurrence. These are independent at the high-width arithmetic and at the offset handling, and the result applies to the actual origin trajectory (not synthetic initial states).

## 2. Independently executed exact calculations

Fixed record format [k,u,r,X mod 2^r,Y mod 2^r,[W_−13,W_−12,W_−2,W_0,W_36] mod 2^r]. For k=25,26,27,28,29,30,31, use r=(6,6,5,4,3,2,1) respectively and all positive odd u<2^r. There are 95 records. Both emitted the complete identical list, SHA256 of compact JSON:

    f0ed1930828e2fca29b3b14ff5f587834f043cea1067e4498e19b8bca8b84e00

- BoundaryGate32.py: segmented packed Boolean recurrence. Build the established exact borrow word C_26 on one full period, stream chunks of 3·2^21 bits, carry the last two b_l bits for each layer, and apply the triangular recurrence's packed prefix inverse per chunk. More explicitly, if previous bits are q=b_l(n−2),p=b_l(n−1), first flip local forcing positions 0 and 1 by p+q and p respectively; then solve with zero initial bits using the already proved inverse. Restore the true last bits when building the next borrow from majority. This inductively agrees with the original modular orbit. Query residues in [0,P_l) and the true two bits at P_l,P_l+1 for the established half-period phase shift to reconstruct queried positions in the second half of P_(l+1). Last represented query 6,442,450,945; actual 115.12 s, EXIT0. A separate small direct comparison of all 31 low-scale pairs/186 actual index probes also passed.
- BoundaryGateLiteral.c with BoundaryGateLiteral.py: literal uint64 scalar origin recurrence, no small quotient or half-shift formula used. It computes the exact residue of the original signed recurrence modulo 2^64 because subtraction projects to the modular ring and XOR respects the signed low 64 bits; no signed cast or magnitude assumption enters this residue comparison. Directly queried each B, B+1 and all five B+j, a total of 570 distinct probes through 12,683,575,332; actual 23.43 s, EXIT0. The archive contains both original logs.

Reproduce:

    python3 BoundaryGate32.py 12 8 7 7
    python3 BoundaryGate32.py 32 26 21 25
    cc -O3 -std=c11 BoundaryGateLiteral.c -o /tmp/a182510-boundary-literal
    python3 BoundaryGateLiteral.py /tmp/a182510-boundary-literal 32 25

## 3. Complete survivor table at the stated precision

The entries below are u residues that survive the modular filter, written in each row's modulus. An empty entry is an all-odd-u exclusion at that offset. Nonempty entries are not zeros.

| k | Modulus of u | −13 | −12 | −2 | 0 | +36 |
|---|---:|---|---|---|---|---|
| 25 | 64 | 15,17,23,25,47,49,55,57 | none | 11,13,27,29 | none | none |
| 26 | 64 | none | none | 25,57 | none | none |
| 27 | 32 | none | none | none | none | none |
| 28 | 16 | 11,15 | none | none | 7,15 | 1,5,9,13 |
| 29 | 8  | none | none | 3,7 | none | none |
| 30 | 4  | 3 | 1,3 | none | none | none |
| 31 | 2  | none | 1 | 1 | 1 | 1 |

The new and useful infinite consequences beyond the parity gate include:
1. k=26, absolute precision 2^32 (r=6): all five offsets nonzero for every odd u except u≡25 mod32. Even in the exceptional multiplier class, only offset −2 is still possible. Offset −13 (phase two) is newly excluded for every odd u at this entire valuation. The three phase-zero offsets were already excluded by parity here; do not recount them.
2. k=28, absolute precision 2^32 (r=4): all five nonzero for u≡3 mod16. The entire offset −12 is newly excluded for every odd u; phase one was already excluded by parity.
3. k=29, absolute precision 2^32 (r=3): all five nonzero for u≡1 mod4. The entire phase-zero group {−12,0,+36} is newly excluded for every odd u. The phase-two offset −13 was already excluded by parity.
4. At k=30, r=2, offsets 0,+36 are always excluded (new), and −13 is excluded for u≡1 mod4 (new); −12 retains all odd residues at this precision. Interfaces of the table with the lower k=25 range and k=31 are also literal gates.
5. k=27 is yesterday's all-one parity stratum. Its repeated numerical match is an audit, not a new exclusion.

At all these k>=25, P_21 divides B; the official first-new-zero phase residue lists therefore include the five boundary representatives under discussion as appropriate. This is a genuine partial tightening of the actual target, not a replacement of its phase inequalities, and other k and surviving multipliers remain.
