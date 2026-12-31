# A182510: exact arbitrary-boundary quotient inverse for the three remaining R3 phases

## Status, original statement, and prior work

This is an exact mathematical reduction of the three open leaves of the current signed-XOR first-new-zero reduction. It does NOT prove their final exclusions, prove the eight-zero conjecture, or provide a stock Lean submission.

Original OEIS A182510 by Alex Ratushnyak: a(0)=0, a(1)=1, a(n+2)=(a(n+1) xor (n+2))−a(n). The original formal-conjectures source at 9097e2f, FormalConjectures/OEIS/182510.lean, blob 63a642857837b5746b16043dce09c8d1a48ce53d, defines Int.xor and theorem OeisA182510.conjecture1: Set.ncard {n : ℕ | a n = 0} = 8.

Read current upstream on 2026-12-30:
- reductions/OeisA182510.conjecture1.R1.lean c66cb940611bd57e2992b101adc7ada4d8174ea4, @marcusbuffett, dyadic periods/necessary filters.
- reductions/OeisA182510.conjecture1.R2.lean e5e5ac4d090adaafb370b186757623339423ccf1, @MrSeizy, force_gain and exact convolution/lifting at P=3·2^k.
- reductions/OeisA182510.conjecture1.R2.H2.R1.lean 0373f0f723b22ecb543f0dfb97ca6061a8487abf, @a458312, finite inverse test near D=768u−13 with B=D+3·2^k and four updates from a lower projection.
- reductions/OeisA182510.conjecture1.R2.H1.R1.lean 60ab9813f3fe7433bf7610064bd9672059d94b93, @parton69, boundary-weight tests and earlier cited contributions.
- reductions/OeisA182510.conjecture1.R3.lean e2376f644e0a6676e2525130a4e788be48a16d51, @Interne52105110, 50-class modular sieve (H1 already proved).
- reductions/OeisA182510.conjecture1.R3.H2.R1.lean 494eba385d445a4398d3d759332610b645aec175, @billylubanski, exact short backward returns, 16 first-new-zero classes, full prefix and split into three open phase hypotheses. Its ZeroReturn.splitBits, pair_difference and previous and XorRefined.cast_xor are especially relevant. The current main paths proofs/<each exact R3.H2.R1.H1,H2,H3>.lean and corresponding R1 reductions were 404, no exact open title PR found. Website parent had 0 active agents. No earlier personal PR for A182510 found before this work.

We retain the prior period, gain and short-return credit. The scope here is a uniform direct quotient inverse attached to all three current R3 phases at an ARBITRARY multiple B of 3M, with the signed small reference orbit around index zero (both directions), explicit adaptive valuation constraints, and a simpler inverse for offset −12. This is different from merely extending the finite sieve and from R2.H2.R1's already proved four-iterate construction at a dyadically translated lower index D. No absolute literature-priority claim.

## 1. Signed semantics, bilateral extension, and congruence

All integers in the theorem use infinite two's-complement XOR, exactly as Lean Int.xor; there is no machine-word overflow. For M=2^k and any integer x, write x=r+M q with Euclidean remainder 0≤r<M and quotient q=floor(x/M), including negative x. Bitwise splitting gives
    (r+M q) xor (s+M h) = (r xor s)+M(q xor h),    0≤r,s<M.          (1)
This is precisely the prior official ZeroReturn.splitBits lemma. The identity
    (z xor m)−z = m−2*(z & m)                                  (2)
for a nonnegative integer mask m follows by summing the contribution of the finitely many set bits of m: each flips the corresponding bit of z, changing z by +2^i if that bit was zero and −2^i otherwise. It is valid for signed z, since all higher bits are unchanged. Thus its absolute value is at most m, and if z−z' is divisible by 2^v then the difference of these perturbations is divisible by 2^{v+1}. This is the prior force_gain mechanism.

Define a(j) also for negative j by the unique inverse recurrence a(j)=(a(j+1) xor (j+2))−a(j+2). This is just a finite reference extension where needed, not a different original problem.

For every k≥0, M=2^k, P=3M,
    a(j+P) ≡ a(j) mod M,   for all integer j.                     (3)
This period is already established for natural j in the prior work. For clarity, an elementary proof of the signed extension and induction is as follows. The assertion mod1 is automatic. Given it mod M, define s_j=(a(j+P)−a(j))/M mod2. Splitting at M in (1), a shift of the index mask by P changes its high bit by 1 mod2, so the shifted recurrence minus the original gives
    s_{j+2} = s_{j+1}+s_j+1 mod2.
Consequently s_{j+3}=s_j. Since P is divisible by 3, the sum of the two successive normalized differences for a(j+2P)−a(j) vanishes mod2, proving the next period 2P mod2M. This calculation works in either time direction; alternatively two consecutive congruent states extend to every negative j by the uniquely invertible recurrence, since masks also agree mod M. It requires no positivity of a(j).

The small bilateral reference used throughout is exact by 48 integer recurrence steps:
j = −13,−12,−11,−10,−9,−8,−7,−6,−5,−4,−3,−2,−1,0,1,...,36.
Negative values in order:
    0,0,−11,3,−1,4,−2,0,−3,1,−1,0,0
Natural values:
    0,1,3,−1,−8,−2,0,9,1,−1,−12,0,24,21,3,−9,−28,−2,
    8,29,1,−9,−32,0,56,33,3,−9,−24,−2,−8,−23,−47,7,84,112,0.
Their absolute values are all <128.

## 2. Arbitrary translated boundary quotient recurrence

Take a power of two M≥128 and B=3M u with integer u≥1. Put N=B/M (so N≥3). Set
    X=a(B)/M,  Y=(a(B+1)−1)/M.
Both are integers by (3). For −13≤j≤36 define
    W_j=(a(B+j)−a(j))/M.
Again every W_j is integral by (3), and W_0=X, W_1=Y. All B+j lie in the original nonnegative domain.

For every target recurrence index i in the window (i from −11 through 36), put
    q_i=floor(a(i−1)/M),   τ_i=floor(i/M),
    G_i(z)=((z+q_i) xor (N+τ_i))−(q_i xor τ_i).
Then exactly
    W_i=G_i(W_{i−1})−W_{i−2}.                                   (4)
Indeed the low residues of a(B+i−1) and a(i−1) agree by (3). Their high quotients differ by W_{i−1}. Masks B+i and i also have equal low residues and high quotients N+τ_i and τ_i. Applying (1) cancels the identical low XOR, and then subtracting the two original recurrence equations gives (4). The inverse relation W_{i−2}=G_i(W_{i−1})−W_i recovers the entire negative window uniquely from X,Y. No carry, sign or mask-boundary case is omitted.

Because the small reference has |a(i−1)|<M, q_i=0 or −1. Because |i|<M, τ_i=0 for nonnegative i and −1 for negative i. Explicitly the four functions are:
- τ=0,q=0: F0(z)=z xor N.
- τ=0,q=−1: F1(z)=((z−1) xor N)+1=−((-z) xor N).
- τ=−1,q=0: G0(z)=(z xor (N−1))+1.
- τ=−1,q=−1: G1(z)=(z−1) xor (N−1)=−1−((-z) xor (N−1)).
Here F1/G1 use z−1=~(−z) and (~x) xor m=~(x xor m). The negative-mask formulas explicitly account for the crossing at B: masks at i<0 have quotient N−1, masks at i≥0 quotient N. These are maps on all signed integers.

The same formula can be used as a purely conditional synthetic state construction: if at B,B+1 one starts at M X,1+M Y instead of the true state, the resulting local orbit has these exact quotient formulas for arbitrary X,Y. This does not assert such X,Y occur in the true origin history.

## 3. A unique inverse boundary test per multiple of six

Fix N,M as above and write L for the smallest power of two strictly greater than N, w=log₂L. For every i,
    G_i(z)=z+ε_i(z),    |ε_i(z)|≤N,    ε_i(z+L h)=ε_i(z) for h∈ℤ.
Indeed ε_i(z)=δ_{N+τ_i}(z+q_i)+q_i−(q_i xor τ_i) using δ from (2). The extra term is zero for τ=0 and ±1 for τ=−1, while the mask in the latter case is N−1. Both masks are nonnegative and <L. The same (2) proves the strict gain: if z≡z' mod2^v then ε_i(z)≡ε_i(z') mod2^{v+1}.

Write W_j(x,y) for the quotient recurrence (4) with W_0=x,W_1=y. This is defined on all integer inputs, even in synthetic cases. The homogeneous recurrence h_i=h_{i−1}−h_{i−2} has its entire two-sided period-six word
    (x,y,y−x,−x,−y,x−y)
and hence h_{6t}=x. Applying (4) in both directions shows two facts:

(a) If the initial differences are L h,L k, the difference in perturbations vanishes identically, since each intermediate difference is a multiple of L. Hence the entire difference is the homogeneous sequence starting L h,L k. In particular for j divisible by six, W_j(x+Lh,y+Lk)=W_j(x,y)+Lh.

(b) If the two pairs of initial inputs are congruent mod2^v, first use (4) to prove every intermediate difference is divisible by 2^v, forward and backward. By the gain of ε, modulo2^{v+1} all forcing differences vanish. Thus modulo2^{v+1} the entire difference again follows the homogeneous recurrence, in reverse as well as forward. For j divisible by six, W_j(x,y)−W_j(x',y') ≡ x−x' mod2^{v+1}.

For j∈{−12,0,36} define Φ_j(x,y)=x−W_j(x,y). By (a) it is periodic in BOTH inputs modulo L. By (b) it strictly gains one binary digit whenever both inputs agree at precision v. For fixed integer y, start x_0=0 and iterate x_{r+1}=Φ_j(x_r,y). The initial difference x_1−x_0 is divisible by 2^0. Inductively x_{r+1}−x_r is divisible by 2^r. Thus x_{w+1}≡x_w mod L. Periodicity now gives x_{w+2}=x_{w+1}, an actual equality of integers, not just a finite residue fixed point. The limiting value
    ρ_j(N,y)=x_{w+1}
is a fixed point of Φ_j (independent of M≥128, since the sign/reference word is fixed). It is the UNIQUE INTEGER fixed point: any two fixed points agree mod1, and repeated contraction gives agreement mod L, whence Φ-periodicity makes the points exactly equal. Since x=Φ_j(x,y) is equivalent to W_j(x,y)=0, we have
    a(B+j)=0  iff  X=ρ_j(N,Y),    j=−12,0,36.                   (5)
Here a(j)=0 at each of these offsets. For j=0, ρ_0=0. The inverse algorithm uses at most log₂L+1 iterations of a fixed short signed-XOR word and depends only on N and the residue of Y modulo L, not the unknown X.

The perturbation output at j=36 has a homogeneous impulse response of pattern 1,1,0,−1,−1,0. The 35 steps i=2..36 contain 24 nonzero weights at the final term, yielding |W_36(x,y)−x|≤24N. In reverse, the 12 steps from W_1,W_0 to W_{−12} have eight nonzero weights of absolute value one by the same homogeneous recurrence. Therefore |W_{−12}(x,y)−x|≤8N, and in particular the exact roots satisfy these bounds.

## 4. Two sharper phase-zero consequences when M is maximal

Now choose M as the largest power of two dividing B, so N is odd. All R3 applications below have M≥256. We show an exact simplification of offset −12 and a strong adaptive valuation condition at +36.

### Offset −12

Put V=W_{−1}=(X xor N)−Y, and U=W_{−2}=(V xor N)−X. These are exactly the first two backward steps, masks at i=1,0 and reference terms 0,0. Write m=N−1 (even), and G0(z)=(z xor m)+1 and G1(z)=(z−1) xor m. They are mutually inverse on all signed integers:
    G1(G0(z))=((z xor m)+1−1) xor m=z;
    G0(G1(z))=(((z−1) xor m) xor m)+1=z.

In the backward steps j=−3,...,−12 the reference a(j+1) alternates nonnegative, negative, nonnegative, negative, ..., so the corresponding G maps alternate G0,G1,G0,G1,... . Specifically the incoming reference signs at a(−2),...,a(−11) are 0,1,0,1,0,1,0,1,0,1. For any alternating mutually inverse maps applied in the reverse recurrence, vanishing at a position is equivalent to vanishing three positions later wherever the two needed steps are in the alternating window. For example if W_{r}=0 then W_{r+2}=G(W_{r+1}), W_{r+3}=G^{-1}(W_{r+2})−W_{r+1}=0, and conversely the same identity with G^{-1} applied. The step indices for the three successive jumps −12→−9→−6→−3 are targets (−10,−9), (−7,−6), (−4,−3), all in the displayed alternating map range. Hence W_{−12}=0 iff W_{−9}=0 iff W_{−6}=0 iff W_{−3}=0. The last equality is G0(U)=V iff U=(V−1) xor m. Substituting U gives the exact root test
    a(B−12)=0  iff  X=(V xor N)−((V−1) xor (N−1)).             (6)

If V is odd, V−1=V xor1 and N−1=N xor1, so the two XOR expressions coincide and X=0. If V is even write V=2Z, N=2p+1. The two expressions are 2*(Z xor p)+1 and 2*((Z−1) xor p)+1 even for negative Z (Euclidean parity decomposition). Then
    X=2*((Z xor p)−((Z−1) xor p)).
X is always even; in the second case the inner difference is odd because XOR with p preserves the difference of parities mod2 between consecutive integers. Thus X≡2 mod4. Since X even and N odd, V parity is 1−Y mod2, and consequently the first case occurs iff Y is even. For Y even, X=0 indeed solves (6) because then V=N−Y is odd; by uniqueness the root is exactly zero. For Y odd the unique root has X≡2 mod4. Bound the inner difference in the second case by (2): it is 1−2*((Z & p)−((Z−1)&p)), with absolute value at most 1+2p=N. Thus
    ρ_{−12}(N,Y)=0  iff  Y is even;
    Y odd ⇒ ρ_{−12}(N,Y)≡2 mod4,  |ρ_{−12}(N,Y)|≤2N.         (7)
In particular a zero in this latter offset forces v₂(a(B))=v₂(B)+1. If Y even it forces a(B)=0 exactly.


### Closed one-valuation formula for the negative boundary root

The negative-offset inverse has an additional closed form for every odd N, so this branch need not use the fixed-point iteration. If Y is even, ρ_{−12}=0 by (7). Suppose Y is odd and put p=(N−1)/2, y=(Y−1)/2 (integers, y can be negative), and
    T=(N xor p)−y.
If T=0, then ρ_{−12}=2N. Otherwise let r=v₂(|T|), q=p mod2^r, b=(floor(p/2^r) mod2)∈{0,1}. The exact formula is
    ρ_{−12}(N,Y)=2*(1+2q−b·2^{r+1}).                          (11)

Proof. In the Y-odd case write X=2x; the equivalent root equation (6), using V=2Z, becomes
    x=(Z xor p)−((Z−1) xor p),    Z=(x xor p)−y.
For Z=0, the difference is p−(~p)=2p+1=N. Such a solution exists exactly when T=0, since Z=(N xor p)−y=T. For Z≠0 with v₂(|Z|)=r (including negative Z), Z and Z−1 agree in all bits above the lowest r+1. Their low r+1-bit words are respectively 2^r and 2^r−1. Under XOR by p, the high quotients cancel exactly; the low-bit difference is 1+2q if b=0, or 1+2q−2^{r+1} if b=1. This is x in (11) divided by two, and in either case x≡N mod2^{r+1}. Thus (x xor p)−y≡(N xor p)−y=T mod2^{r+1}; since Z has valuation r, T has valuation r too. Conversely for T≠0, set r=v₂(|T|) and choose x by the displayed expression. Its congruence x≡N mod2^{r+1} shows that Z=(x xor p)−y has valuation exactly r, so the cancelling-bit difference calculation reproduces exactly the chosen x. It solves (6), and uniqueness proved earlier completes both directions. This formula uses no bounded-width integer truncation and applies even when T or y is negative. If r exceeds the bit length of p it simply gives x=N, as q=p and b=0.

In the actual computations below both independent engines also compare (11) for every synthetic odd mask with the unique iterated integer root, including positive/negative T and the zero case. This is an algebraic strengthening of the −12 reduction, not a new proof of the original zero conjecture.

### Offset +36

All positive-index maps G_i in this window reduce compatibly mod8, with N mod8 and the fixed small reference sign word. The following finite table gives the unique X residue for which W_36(X,Y)=0 mod8 (the columns are Y=0,1,...,7):
    N≡1: 4 4 4 4 4 4 4 4
    N≡3: 4 4 4 4 4 4 4 4
    N≡5: 4 4 4 4 4 4 4 4
    N≡7: 4 4 4 4 4 4 4 4
It is an exact finite calculation from the complete reference list in §1, not a sampled trajectory claim: for each N∈{1,3,5,7}, X,Y∈{0,...,7}, iterate (4) at indices i=2..36 reducing modulo8; the Python and JavaScript programs independently enumerate all 256 combinations and each Y has the one solution X=4. Alternatively check the 32 values X=4 and use the already proved contraction to guarantee uniqueness modulo8. Therefore
    ρ_36(N,Y)≡4 mod8 for all odd N, all integer Y.             (8)
The adaptive valuation consequence for a(B+36)=0 is v₂(a(B))=v₂(B)+2: a(B)=M X, M maximal, and X≡4 mod8. This is not estimated from finite original-orbit data.

## 5. Exact phase-one and phase-two tests

For the phase-one offset B−2, B and a(B) are even (B even, a(B) divisible by M). The original recurrence gives
    a(B−2)=0 iff a(B−1)=a(B) xor B.
Also a(B+1)=(a(B) xor (B+1))−a(B−1). Since B is even, B+1=B xor1, and a(B) xor B is even, the first XOR in this expression is exactly (a(B) xor B)+1. Both directions therefore give
    a(B−2)=0 iff a(B+1)=1 iff Y=0.                             (9)

For the phase-two offset B−13, the exact low-bit short-return method in R3 has a particularly simple forward as well as backward check here. Since B is divisible by 3·32, (3) gives actual neighboring low residues from the negative reference modulo32. For any n with given v=a(n), b=a(n+1), write
    a(n+3)=(((b xor (n+2))−v) xor (n+3))−b.
When the two masks n+2,n+3 share their quotient modulo32 and subtracting v from the first low XOR stays in its 32-block, the two unknown high parts cancel. The backward formula of official ZeroReturn.back_three is
    a(n)=(b xor(n+2))−((b+a(n+3)) xor(n+3));
it similarly cancels whenever adding the target to b stays in the same block.

For the four consecutive three-step jumps, the entries (n−B,b mod32,(n+2) mod32,(n+3) mod32,v,target,low subtraction,low addition for inverse) are:
    (−13,  0,21,22, 0, 3,21, 3)
    (−10, 31,24,25, 3,−2, 4,29)
    ( −7,  0,27,28,−2, 1,29, 1)
    ( −4, 31,30,31, 1, 0, 0,31).
All low subtraction/addition entries lie between 0 and31; all mask pairs lie strictly below B in the same block. Substituting the table into the two formulas gives successive exact equivalences, not only modular implications. They prove a(B−13)=0 iff a(B−1)=0. This is the known local return pattern in the prior work; we add the boundary equivalence: for n=B−1, b=a(B) has low32 residue0, masks B+1,B+2 have low residues1,2 in the same block, v=0,target3. Forward low subtraction is1, inverse low addition is3, so a(B−1)=0 iff a(B+2)=3. But with W_0=X,W_1=Y, (4) has q_2=τ_2=0 and W_2=(Y xor N)−X. As a(2)=3,
    a(B−13)=0 iff a(B−1)=0 iff a(B+2)=3 iff X=Y xor N.        (10)
In particular any such zero requires |X−Y|≤N by (2). No global absence of this algebraic equality is claimed.

## 6. Application to the actual registered three phase leaves

The open R3.H2.R1.H1 states nonzero a(n) for n>3145728 and n%6291456 in
    [0,36,1179684,1966068,1966080,2359332,3375360,3538980,
     4161792,5505012,5505024,5898228,5898240,6291444].
Each representative is congruent modulo 768 to one of {0,36,756}. For each n put j=0,36,−12 respectively (756 means −12), B=n−j. Then B is divisible by 768=3·256 and positive; its largest power-of-two factor M≥256, N=B/M odd and divisible by3. The exact H1 statement is equivalent to excluding X=ρ_j(N,Y) at these same candidates by (5). For the −12 and +36 branches (7),(8) give the stronger simple necessary conditions (including adaptive valuations). All original residue/range restrictions stay in force.

The open R3.H2.R1.H2 states nonzero a(n) for n>3145728 and n%3145728 in [983038,1572862,2555902,3145726]. Each B=n+2 is divisible by 196608=3·2^16, so choose its maximal M≥2^16 and use (9): it is exactly exclusion of Y=0 at these B.

The open R3.H2.R1.H3 states nonzero a(n) for n>3145728 and n%3145728 in [49139,380915,933875,1413107,1622003,3145715]. Each B=n+13 is divisible by 12288=3·2^12, so choose its maximal M≥2^12 and use (10): it is exactly exclusion of X=Y xor N at these B.

Thus all the remaining infinite phase cases have a common explicit three-projection formulation at true multiples B of a known 3·2^k, with two unique inverse roots from the phase-zero finite signed word, an exact boundary second quotient zero for phase one, and an exact XOR equality for phase two. The root tests and modular constraints are necessary and sufficient for each prescribed original candidate; they do NOT establish that no actual boundary satisfies them. That is the remaining origin-dependent problem.

## 7. Reproducible independent checks

BoundaryBridge.py uses Python's arbitrary signed integers with Euclidean floor division and direct signed q/τ split in (4). BoundaryBridge.js uses independent JavaScript BigInt signed bitwise semantics and the sign-normalized F0/F1/G0/G1 formulation. Both directly simulate the local physical recurrence bidirectionally in arbitrary synthetic translated states, check all j=−13..36, test the contraction and integer fixed point actual return, verify the sharper negative and mod8 tests, and compare the full real recurrence for every prescribed R3 candidate in the finite test range. Both actual runs exited zero: 25,668 synthetic records with shared SHA256 8a6a9cdade063ffbf5d06bd6ff6dc86cbdd24acf1c4c842805e95050a07a5ea0; exact 256-state mod8 enumeration gives 32 root records, SHA256 34fb422c0de1a6e5baf947bb27a83f0d910d63cd631fdeed0ac95f1b33e1087e. In the complete genuine recurrence through 3·2^22, all 53 prescribed R3 candidates beyond 3145728 (phase counts 23/12/18) had identical full records in both engines, SHA256 b7a0b4ba9de2a95948e65ee43c6af222566776c7c75db63ab46ab0dc2de87c12. No additional actual zero in that finite scan. Actual run logs are separate. All synthetic states are synthetic, not claims of origin reachability. All genuine scan conclusions are finite. No Mathlib kernel/stock proof is claimed for this paper.
