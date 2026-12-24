# Exact local discriminant obstructions for square-additive 5 × 5 grids

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-23 Beijing time. Number theoretic stage for MSE 3099983. Applies to arbitrary corner value and support, unlike the earlier translated zero-corner branch. This does not settle the existence of the integer grid.

## Statement

For a list of distinct entries X define V(X) = product of absolute pairwise differences within X, and write D = V(A)V(B). For a prime p call a square-additive grid in Z_p primitive at p if at least one of its 25 square sums is a unit. Each side must have five distinct entries, but an entry can be zero; cross-side collisions are immaterial.

The minimum of v_p(D) for such a local grid is exactly:

| p | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 43 | 47 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| minimum | 70 | 24 | 14 | 10 | 7 | 6 | 4 | 4 | 3 | 2 | 2 | 2 | 1 | 1 |

The minimum is zero for every other prime, including 41. The individual minimizing grids are exact local constructions in Z_p, with integer labels. Their sums need not be integer squares. The lower bounds on the finite odd-prime table are reproducible computer-assisted statements. The p=2 proof below uses only small explicit valuation cases and has a separate modulo-512 verification.

For any integer square-additive 5 × 5 grid, translate oppositely by -min(A) on A and +min(A) on B. Min(A) becomes zero, B now consists of nonnegative square cells, and every element on the first side is a difference of two square cells. Let g be the gcd of all 25 nonnegative square roots. At least one root is nonzero since the two sides have distinct labels; g>0. Every translated label is divisible by g². Dividing both sides by g² preserves size, nonnegativity, and square-additivity and makes the grid primitive at every p. For the resulting primitive grid the following integer divides D:

    16012602509880447702844892214362401286495050230461449120752018909959639846092800000000000000

In particular span(A) span(B) >= 6,452,120,066 and the largest cell root is at least 401. These are conditions on the primitive normalization, not height bounds for constructing a grid.

## Basic valuation bookkeeping

Let C(k)=k(k-1)/2 and U_p(k)=sum over 1<=d<k of (k-d)v_p(d), with U_p(0)=U_p(1)=0. For any k distinct elements of Z_p, v_p(V(X)) >= U_p(k). At each depth h>=1, count all same-residue pairs in Z/p^h. Their sum over h is the valuation of V(X). The count at one depth is minimized by distributing k elements as equally as possible over the p^h classes: moving an element from a class of occupancy q to one of occupancy r with q>=r+2 decreases C(q)+C(r). Consecutive integers 0,...,k-1 balance every depth simultaneously. Within a fixed residue class modulo p^h, the cost is at least h C(k)+U_p(k) by translating and dividing by p^h. For k<=5, U_p is zero for odd p>=5; U_3(k)=max(k-3,0); U_2(k) for k=0,...,5 is [0,0,0,1,2,5].

The local square test used throughout is exact: a nonzero x in Z_p is a square iff v_p(x) is even and its unit part is a quadratic residue modulo p for odd p, or is 1 modulo 8 for p=2. For odd p, a unit root mod p lifts one digit at a time because 2r is a unit. For p=2, an odd square is 1 mod 8. Conversely start from an odd root modulo 8. For j>=3, replacing a root r mod 2^j by r+2^(j-1) changes its square by 2^j mod 2^(j+1), since r is odd and 2j-2>=j+1. Thus one of those two roots works at the next precision. Successive changes tend to zero 2-adically, giving the root. Zero is itself a square.

## Odd-prime finite lower certificate

Translate a row entry having a unit cell to zero, adding the inverse shift to B. Let Q be the squares in F_p, including zero. Now all B residues lie in Q and at least one is nonzero. Multiplying both sides by the reciprocal of an actual unit B entry, itself a square because A has a zero entry, is allowed, preserving valuations and all square statuses. Thus the B residue multiset may be assumed to contain 1. The algorithm enumerates exactly the multisets 1 plus four entries from Q, not just five distinct field elements. A residues must include zero, and lie in the intersection of Q-b over occupied B residues b.

At a residue a in A with m occurrences, and at b in B with n occurrences, call the classes linked if a+b=0 in F_p. Links form a matching of occupied classes, since each class has only one opposite. If linked, each cell between these classes is a square divisible by p, hence divisible by p². Fixing a representative of either class proves that all labels within the opposite class are equal mod p². Thus the total of these two classes is at least 2(C(m)+C(n)); ignoring all deeper linked-class costs is safe. Unlinked classes still contribute C(k)+U_p(k). No cross-class pairs contribute to v_p(V) because they differ mod p.

For clarity, this yields the exact finite *relaxed* lower minimization computed by both implementations. For a B multiset let the base cost be the sum of C(n)+U_p(n) over its occupied classes. For each allowed a give multiplicity m, require the sum of the A multiplicities to be five and the one at zero to be positive, and add:
- zero if m=0;
- C(m)+U_p(m) if m>0 and -a is not occupied on B;
- 2C(m)+C(n)-U_p(n) if m>0 and linked with a B class of size n.

There is no double counting because every B class receives its link adjustment at most once. Minimizing does not assert every relaxed pattern lifts. The supplied dynamic program tracks minimum cost at each used A multiplicity from zero to five, with transitions adding that class's contribution. Its correctness follows by induction over the ordered allowed classes. The independent replay does not scale to force 1; it enumerates all non-all-zero B profiles as support subsets of Q followed by positive compositions of five. It then picks A occurrences in increasing residue order and computes the cost increment when adding each occurrence, pruning only when the running cost is at least the claimed lower bound. Indeed all future increments are nonnegative: C(n)>=U_p(n) for odd p and n<=5. The main table is fully covered by these two schemes; each agrees with the bounds in the statement.

### Exact lift witnesses, not just residues

The positive-minimum residue profiles are recorded in replay.py. Their concrete local lifts work as follows. At an unlinked class with residue r and size k use r+p*i for i=0,...,k-1. Every cell connecting unlike-opposite residue classes remains a nonzero field square, hence a square in Z_p. At a link a+b=0, take representatives of form a+p²u and -a+p²v, being free to use -a rather than its least nonnegative congruent residue. The only linked class with more than one A or B label in any of the supplied witnesses is one of the two following types (all others are 1×1):
- p=7, at (a,b)=(0,0), use u,v both from {0,1}. Their sums 0,1,2 are squares in Z_7; the two residual within-class differences are one.
- p=11, at (0,0), use u=0 and v in {1,3}, both unit squares in Z_11, with within-class difference two.

At a 1×1 link use u=v=0. Thus every displayed profile achieves the relaxed lower exactly for its prime. Every lifted side has five distinct labels and at least one unit cell. The replay constructs these integer labels and tests all their valuations and exact p-adic square criteria directly.

### All remaining odd primes

For 41 and primes 53 through 131, the replay gives explicit five-distinct-by-five-distinct compatible field profiles, with zero links lifted exactly as above (all are 1×1). They are independently confirmed by the Lean witness table. For p>=137 use the bipartite addition graph on two copies of F_p, with degree (p+1)/2 on each side. Double count the pairs of a right vertex and a five-element subset of its neighbors. The mean common-neighbor count of a five-element left subset is

    p * binom((p+1)/2,5) / binom(p,5)
      = (p+1)(p-5)(p-7) / [32(p-2)(p-4)]
      > (p-6)/32 > 4.

The first inequality follows after multiplication by the positive denominator: the difference of the numerator and (p-6)(p-2)(p-4) is p²-21p+83, positive for p>=137. An integer-valued count with mean >4 attains at least five. Pick five common neighbors. All labels on each side are distinct mod p, so all zero links are 1×1 and lift as before, with unit cells elsewhere. This proves local minimum zero for every remaining prime.

## Exact dyadic minimum

If both sides occupy both parity classes, select one even and one odd label from each side. The two even cross-sums have total 0 mod 4 as even squares, while the two odd ones have total 2 mod 4, contradicting equality of the diagonal totals of an additive rectangle. Thus one side is monochromatic mod 2. If all sums are odd, they are all 1 mod 8, so each side is constant mod 8. The lower bound is 2[3C(5)+U_2(5)]=70. It is attained in Z_2 by A=8{0,1,2,3,4} and B=1+8{0,1,2,3,4}. A primitive grid cannot have all squares even.

In the remaining case take the mixed side to be A and translate a B label to zero, preserving all sums. Let b be the minimum of v_2 of all B differences. A row of odd sums forces B constant mod 8, hence b>=3. Write B=2^b V; V contains both parities. The fixed row label x has the following alternatives:
- v_2(x)=c<b: all that row's sums have valuation c. Thus c is even, and all odd parts are 1 mod 8. A B difference attaining valuation b then implies b-c>=3, so c<=b-3. All rows of this type c are themselves congruent to 2^c modulo 2^(c+3), since B contains zero.
- x divisible by 2^b: after dividing the sums by 2^b, both parities occur. An odd resulting value is possible, so b must be even. Call these rows high. They are all in a single residue class modulo 2^b.

For b>=7 B alone costs at least 10b+5>70. For b=3, only c=0 is possible, contradicting that A is mixed. For b=5, only the stable groups c=0 and 2 can occur. With e rows of type 2 and 5-e type 0 (1<=e<=4), the bound is at least

    55+3C(5-e)+U_2(5-e)+5C(e)+U_2(e) >=70.

The values of the added term for e=1,2,3,4 are 20,15,19,32. This mixed case also attains 70: A={1,9,17,4,36}, B=32{0,1,2,3,4}; the sums are either odd 1 mod 8 or four times such a unit, and the two separate costs are 15 and 55. For b=6 there are at most three groups for A (types c=0,2, high), each constant mod 8 internally (high labels are 0 mod 64). Five labels in three groups force at least two internal pairs, and hence cost >=6 beyond the B cost >=65.

It remains to consider b=4. There are e>=1 high rows and 5-e>=1 odd rows. Divide the high rows and B by 16, giving a small additive grid U×V, all of whose entries are again squares. V is mixed mod 2, so the high row labels U are monochromatic by the parity rectangle argument; then an odd-sum column forces them congruent mod 8. Let t be the number of odd-sum V columns, u the number of even columns whose sums are 4 mod 8, and z the number of even columns whose sums are 0 mod 8. These types are well-defined because all U are congruent mod 8 and every column has square sums. Here t=1,...,4 and t+u+z=5. Odd columns are congruent mod 8; the u columns are all congruent mod 32, since any square 4 mod 8 is 4 mod 32; the z columns are all congruent mod 16, since any square 0 mod 8 is 0 mod 16. A difference between a u and a z column has valuation exactly 2. These assertions follow by fixing one U label and subtracting it. In the other direction, fixing a column shows U congruent modulo 32 if u>0, and otherwise modulo 16 (z>0 then). Hence

    v_2(V(B)) >= 40+3C(t)+U_2(t)+5C(u)+U_2(u)+4C(z)+U_2(z)+2uz,
    v_2(V(A)) >= 3C(5-e)+U_2(5-e)+(8+[u>0])C(e)+U_2(e).

Adding these bounds gives >=70. The variable B correction after 40, for rows t=1,...,4 and columns u from 0 to 5-t, is respectively [26,19,17,22,32], [16,11,12,19], [14,12,15], [20,20]. The A correction is at least 18 if u=0 and at least 19 if u>0. Thus no deeper search is needed for the analytic dyadic lower bound. The modulo-512 trie verifies the same bound independently by balancing coincident labels at each bit and imposing that all residue cells are squares. It is only a lower certificate; actual dyadic attainment is the explicit local grid.

## Strength and limitation of the local product

For any finite set of primes, sharp valuations can be attained simultaneously by nonnegative integer labels whose cells are squares in the selected Z_p. It is not claimed that these are squares in the ordinary integers. To see the simultaneous assertion, start with the certified grid for each prime. All zero sums occur in disjoint rows and columns since both lists are distinct. For each such sum perturb its B label by p^(2L), where 2L exceeds the existing nonzero cell and gap valuations by at least four. The zero becomes a nonzero square and the unchanged leading residues of the other cells and gaps keep their statuses and valuations. Now the p-adic conditions are open congruence conditions; choose sufficiently many digits at each prime. Apply the Chinese remainder theorem for each label, then choose nonnegative representatives with distinct labels within each side. This shows why the 92-digit divisor is optimal among prime-by-prime minima or any finite combination of these local conditions. It does not assert optimality for genuine integer-square grids or solve H1.

## Consequence for label spans

For five distinct points in an interval of span S, V <= K S^10, where

    K = (3/7)^(3/2)/784,   K² = 27/(256·7^7).

Proof: fix the endpoints at -1 and 1 after rescaling. The product reaches a positive maximum on the compact closed simplex (every collision gives zero). Its log is strictly concave in the three interior positions: each log of a positive difference is concave, and the terms involving the left endpoint are strictly concave in the respective coordinates. Reflection symmetry and uniqueness then force interior positions (-t,0,t). Direct multiplication gives 4t³(1-t²)². The positive maximizer satisfies 3/t=4t/(1-t²), i.e. t²=3/7. Scaling to span one divides by 2^10, giving K. Applying this to both sides and using the divisor M gives 27(span(A)span(B))^10 >= 256·7^7 M. Exact integer comparison gives the claimed lower bound. If the largest root were <=400, the largest cell would be <=160000. The two spans sum to the largest minus the smallest cell, hence are <=160000 in total, implying product <=80000²=6,400,000,000, a contradiction.

## Verification scope

Lean checks residue classification facts, rectangle disparity and the mod-p² gap implication, the finite dyadic valuation cases, arithmetic comparison for the divisor and spans, and certified finite odd-prime tables as listed in VERIFY.md. The bridge from arbitrary p-adic grids to the finite recurrence, the p-adic square test/lifts, the large-prime double count, the CRT and the real maximum are written proofs. The independent Python enumerators use exact integers, with full output preserved. No global integer grid, global nonexistence, official checker run, or official submission is claimed.
