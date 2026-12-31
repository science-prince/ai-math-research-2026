# Adaptive dyadic closure, a fixed-modulus obstruction, and higher-bit block signatures

2026-12-31, dot + GPT-6.2 Sol (max), Wider. Analytic supplement to BoundaryGate32.md and SparseJump.md. No whole registered leaf is proved, no official or Lean/stock result.

## 1. Why a fixed absolute congruence modulus cannot close a whole leaf

Use the exact original dyadic period P_l=3·2^l for a(n) modulo 2^l; the two-sided version follows by reversible propagation from consecutive congruent values. The registered R3.H2.R1 source [current main](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA182510.conjecture1.R3.H2.R1.lean), checked blob 494eba385d445a4398d3d759332610b645aec175, has H1 residues modulo P_21 including 0,36,P_21−12, H2 residues modulo P_20 including P_20−2, and H3 residues modulo P_20 including P_20−13. All require n>3,145,728. The exact bilateral reference values are zero at j=-13,-12,-2,0,36 (full proof/reference in SparseJump.md).

For any fixed precision w choose l>=max(w,21). For every integer t>=1 and any of those offsets let n=j+P_l t. Because P_l is divisible by P_21 and P_20, n falls in the matching original residue list, and n>=P_21−13>3,145,728. Its corresponding term satisfies a(n)≡a(j)=0 modulo 2^l, hence modulo 2^w. Thus in every registered leaf there are infinitely many unavoidable modular candidates at every fixed width. This statement is not a claim that these are true zeros, and does not rule out combining congruences with an absolute value estimate, adaptive valuations, or other exact information. It does rule out proving a whole leaf by showing every input in that leaf fails one of finitely many fixed power-of-two divisibility tests. In particular the width-34 phase-one survivors include the always-present class P_34−2; no further fixed-width scan can make that leaf empty.

## 2. Exact criterion for a finite adaptive closure at a specified k

For a phase p mod3 define the continuous 2-adic extension A_p:Z_2→Z_2 by compatible residues. For z∈Z_2, pick the CRT residue n_l mod P_l with n_l≡p mod3 and n_l≡z mod2^l. The residues a(n_l) mod2^l agree under projections by the exact period. Their inverse limit is A_p(z). If z'≡z mod2^l then the values agree mod2^l, so A_p is 1-Lipschitz. For integer t (including negative), A_(t mod3)(t)=a(t) by the bilateral period.

Fix k, j among the five offsets, and p=j mod3. For odd u∈Z_2^× define
    f_(k,j)(u)=A_p(3·2^k u+j)/2^k .
Divisibility follows from A_p(j)=0 and the Lipschitz property, so this is a well-defined continuous 1-Lipschitz map on the odd units. It agrees on positive odd integers with W_j at the true boundary. (The same map can be defined on all Z_2; at u=0 its zero is automatic, which is why the odd restriction is essential.) At normalized width r the exact survivor residue classes are the odd u mod2^r with f_(k,j)(u)=0 mod2^r. Every such class has infinitely many positive odd representatives. Each level is a projection-compatible binary tree of survivors. If no level is empty, the nested nonempty clopen survivor sets in the compact odd units have nonempty intersection (equivalently, Kőnig's lemma gives a compatible path). The resulting odd 2-adic u is a zero of f. The converse is immediate by reduction. Therefore:

    some finite normalized width excludes all odd multipliers
      iff f_(k,j) has no root in the odd 2-adic units.

For any prescribed finite list of offsets, the same assertion for excluding every offset follows by taking the maximum of their individual finite widths, or equivalently by applying compactness to their finite union. An odd 2-adic root need not be a positive integer and is not an actual orbit zero. This criterion delineates a viable adaptive proof from the fixed-width obstruction above; it does not decide any unresolved root fiber here.

## 3. Exact block transfer by ordered carry signatures

For a low cutoff M=2^k let C_k(n) be the established low subtract-borrow bit (0 or1), and Q_n=floor(a(n)/M). Splitting the signed XOR and subtracting the low remainder gives exactly
    Q_n=(Q_(n−1) XOR floor(n/M))−Q_(n−2)−C_k(n).
Within one high-mask block of length M the integer mask m=floor(n/M) is constant. To evaluate k-normalized digits modulo 2^r, work with the finite pair map
    T_(m,c)(x,y)=(y, (y XOR m)−x−c) modulo 2^r.
Input coordinates may be any signed residues. This supplies a reusable local computation for every constant mask and every actual or synthetic seed.

If two pairs agree modulo 2^j, their normalized difference after applying T has binary vector A(u,v)=(v,u+v), independent of the state, bit c and mask. The signed XOR claim follows because, with the same mask, bit j of the XOR changes exactly when bit j of the input changes, while lower bits agree; the subtraction then gives the displayed linear action. A has order 3 over F2. Hence the product G_b of three successive maps, with carry-triple label b∈{0,1}^3, has identity action on this normalized difference. It follows that each output coordinate bit at level j is its corresponding input bit plus a Boolean polynomial involving only the 2j strictly lower bits (choose a representative with all higher bits zero and compare variations in the two bits at level j; higher bits cannot matter).

Give each of the two level-j bits weight 3^j in the Boolean polynomial algebra over F2 (variables square to themselves). The maximum possible weight of a monomial in strictly lower bits is 2Σ_(i<j)3^i=3^j−1. Let G_b^* be pullback on functions of the state. The difference operator E_b=G_b^*−I lowers weight at least one: the unchanged term of a monomial cancels, and every other term replaced some variable by a polynomial of strictly smaller weight. Repeated lower variables can only reduce weight when reduced in the Boolean algebra. Thus a composition of more than d differences annihilates any function of weighted degree d.

Group the input word within the block into chronological carry triples, leaving at most two tail maps explicit. Expand the product of their pullbacks as a product of (I+E_b). For an output bit at level j, all ordered subword terms of length >3^j vanish. Each remaining ordered label pattern has a coefficient equal to the parity of its number of occurrences as a subsequence of the carry-triple word. These coefficients are independent of the high mask m and of the initial pair. They give an exact common summary from which any constant-mask block evaluation at that level follows. This is not a frequency-only approximation: the order of the subsequence is essential, and the proven weighted-degree bound is for the final coordinate, not for an unrestricted Boolean observable.

### Much smaller explicit summary modulo 4

For any signed integers z,m, z XOR m≡epsilon z+m modulo 4, epsilon=(-1)^m. In a constant-mask block with predecessor pair v and M input carries C_j (j=0..M−1), let
    A_epsilon=[[0,1],[-1,epsilon]],   e=(0,1)^T.
The final pair is exactly
    A_epsilon^M v + Σ_(j=0)^(M−1) A_epsilon^(M−1−j) e (m−C_j) modulo 4.
The matrix has period 6 if epsilon=+1 and period 3 if epsilon=−1, even over the integers. So it suffices to know the six modulo-4 counts of carries in the six slot phases j mod6 in each of the three length-M thirds of C_k's period. Those 18 moments determine all successive constant-mask block transfers modulo 4, for every possible high mask m and predecessor state. In particular for B=3Mu, apply block masks m=0,...,3u−1 starting from Q_−2=Q_−1=0, using the third of C_k corresponding to m mod3. The last two recurrence steps at B,B+1 use the mask 3u and both carry bits zero by the modular period and the small reference; these give X,Y mod4. No exponentially long carry computation is being hidden in the statement: obtaining the moments at high k is the remaining work.

## 4. Constructive recursion for summaries, with scope limits

Write U_(k,p) for the third of C_k at positions p·2^k through (p+1)2^k−1, with p=0,1,2. All three U_(0,p) are the single zero. Construct C_(k+1) as six length-2^k chunks numbered h=0..5. On chunk h the source is U_(k,h mod3), and the index bit at level k is the constant e=h mod2. The two-bit state (x,y) of b_k is passed across chunks, starting from zero. With input c and y'=y XOR e, the transducer emits majority(x,c,1−y') and moves to (y,x XOR y' XOR c). The two outputs for chunks h=2p,2p+1 concatenate to U_(k+1,p).

This gives an exact recursive evaluation procedure for the signatures without materializing the output words. For an output-query finite-state machine M, let Query(k,p,M,s) return the final state and product of its emitted weights in any associative monoid on U_(k,p). At the base feed the single zero. At each recursive chunk use the product of M with the displayed two-bit carry transducer (initialized with the true chunk state) and query U_(k,h mod3). Maintain the true chunk state by the same recursion on the carry transducer alone from the preceding chunk; its end-state function is affine over F2. Combine products in temporal order. To get ordered triple signatures, M groups emitted bits in threes and multiplies 1+x_b in the noncommuting polynomial algebra over F2 truncated at the desired degree. For concatenation the coefficient of pattern w is Σ_j coeff_left(prefix of length j)·coeff_right(remaining suffix), as required. Modulo-4 moments use six slot counters and the additive monoid. This is constructive, but the composed machine can grow as the recursion descends. It is not yet a polynomial-time-in-k signature algorithm.

There is also an exact degree-controlled expansion for ordinary weighted carry moments. If x=b_k(n−2), y'=b_k(n−1) XOR e_k(n), z=b_k(n), c=C_k(n), then
    2C_(k+1)(n)=x+c−y'+z
as ordinary integers, directly from the one-bit borrow subtraction. For a product of d emitted carry bits, multiply by 2^d and expand these d linear expressions. A b_k(j) is parity of a weighted prefix of inputs d_t=C_k(t) XOR e_k(t), where the response selects residues j or j−1 mod3 through t<=j. As an integer its prefix parity is the alternating sum of ordered products of a inputs with coefficient (-2)^(a−1); this is the finite identity (1−Π(1−2d_t))/2. Hence to evaluate a d-fold weighted carry moment modulo 2^q, after multiplying by 2^d it suffices to keep input carry monomials of degree at most q+2d−1: before repeated variables are reduced, degree D has coefficient divisible by 2^(D−d), and so all higher degrees vanish mod 2^(q+d). The factors C_k XOR e_k are affine in C_k with known index-bit constants, so do not increase this bound. This gives a direct alternative weighted-moment recurrence with explicit truncation, not a guarantee that all positional weights or degrees can be kept small across k.

A useful stronger local half-period identity follows from the same subtraction. If shifting by P_k changes (x,y',c,z) to (x XOR alpha,y' XOR delta,c,z XOR alpha XOR delta), the sum of the two C_(k+1) bits as a genuine integer is
    (alpha,delta)=(0,0): 2C_(k+1);
                  (1,0): c+1−y';
                  (0,1): x+c;
                  (1,1): z+c.
So all three nontrivial shift types linearize the integer paired count, not merely its parity. In the one-hot s_k case, the trivial type occurs only at phase p+1 for the unique hot phase p, and in the all-one case the type is (1,0) everywhere. A compact recursive use of this integer identity alongside ordered higher moments is a possible next step, not an asserted global solver.

## Checks

BlockTransferAudit.py includes 264 coordinate checks against chronological literal maps, 50 direct difference truncation checks, 4,096 independent modulus-4 block impulse/moment comparisons, 10 true signed boundary register pairs at k=7..11, and the 32-entry integer shift truth table. The original output is in BlockTransferAudit.log. The fixed absolute obstruction and 2-adic compactness criterion are proofs, not claims from these experiments.
