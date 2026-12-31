# MO 487157 — Maximal-Manhattan-diameter tiles in a prime square

Research-stage paper proof, 2026-12-31. dot + GPT-6.2 Sol (Max), Wider. The original problem and the official remaining leaf are not claimed solved; this is not a Lean or stock-checker submission.

## Statement

Index the cells of the square by {0,…,p−1}². A p-omino is an edge-connected set of p grid cells. Copies may be translated, rotated or reflected (the linear part is a signed permutation of the two coordinates). If p is an odd prime and a p×p square is tiled by p congruent p-ominoes whose common Manhattan diameter is p−1, then each tile is a straight bar.

Equivalently, this rules out every nonconstant monotone E/N step word of p−1 letters as the common tile, even when the copies may mix the two diagonal directions. The same-diagonal sublemma below is stronger in a different way: it works for every odd side length n, with its conclusion not relying on primality.

## 1. Geometry at the diameter bound

A shortest edge path between any two cells of the tile is simple, hence has at most p−1 edges, and its length is at least the Manhattan distance of the two cells. Equality at an extremal pair therefore gives a path of p−1 edges that contains all p cells and has no backward step in either coordinate. Choose a reference orientation in which the path is E/N. It is determined up to translation by a binary word w(1),…,w(p−1), with 1 for E and 0 for N. If w is constant we have a bar, so suppose both letters occur.

Write q₊(x,y)=x+y and q₋(x,y)=x−y. For any finite nonempty set U and integral linear form q, its normalized profile is

    F_q(U;t) = Σ_{z∈U} t^{q(z)−min_{u∈U}q(u)}.

Thus a translation has no effect on the normalized profile, and sign change of q reverses it. Put Q_m(t)=1+t+⋯+t^{m−1}. In the reference orientation the q₊ profile is Q_p, one cell per level. Let g(t) be the q₋ profile and r its degree. The transverse q₋ walk has ±1 steps, both signs occur, and its height range is at most p−2: a separation of p−1 would require all p−1 steps between its extrema to have the same sign. It has at least two inhabited levels. Thus 1≤r≤p−2, g(1)=p, and every nonzero coefficient is strictly between 0 and p. Write g*(t)=t^r g(t⁻¹) for its reversal.

## 2. Mixed diagonal directions are impossible for odd primes

The eight signed permutations act on {q₊,q₋} up to signs. There are two pose families: preserve the two forms separately up to sign, or swap the forms up to sign. A physical copy belongs to exactly one family, since in the nonbar case only one of its two normalized profiles is Q_p.

The square has profile Q_p(t)² along either form. For q₊ this counts x+y; for q₋ use x−y+(p−1)=x+(p−1−y). In particular the possibly negative q₋ exponents are normalized by subtracting the board minimum, not dropped. For either choice of projection, projecting the disjoint partition gives the integer polynomial identity

    Q_p(t)² = A(t)Q_p(t) + B(t)g(t) + C(t)g*(t).

For each placed tile the multiplier is t^(minimum of the tile minus minimum of the board), an ordinary monomial since the tile is inside the board. The polynomials A, B, C collect these actual placement monomials; their values at t=1 are exact tile counts. A collects one entire family; B and C split the other family according to sign. A reflection in q reversal switches g and g* and is already included in this identity.

Reduce coefficients modulo p. Now Q_p(t)=(t−1)^{p−1}, by the characteristic-p identity t^p−1=(t−1)^p. The polynomial g modulo p is nonzero and g(1)=0 modulo p, so write g(t)=(t−1)^d u(t), 1≤d≤r≤p−2 and u(1)≠0. In the Laurent ring, which permits substitution t⁻¹ and has t a unit at t=1,

    g*(t)= (−1)^d (t−1)^d t^{r−d}u(t⁻¹).

Thus its first nonzero coefficient in powers of t−1 is (−1)^d u(1), and a placement monomial has value 1 at t=1. The order-d term of the partition identity gives

    B(1) + (−1)^d C(1) ≡ 0 (mod p).

Suppose both families are used. Then each family size is an integer strictly between 0 and p. If d is even this last congruence is already impossible, since B(1)+C(1) is the size of one family. If d is odd it makes B(1)=C(1), since their absolute difference is less than p, so that family has even size. In the other projection the roles of the two pose families are switched, with the same pair g,g* and the same d; its analogous congruence makes the other family even as well. Their total p is odd, a contradiction.

The proof does not merely compare sums of projected coordinates: it uses the first nonzero Taylor coefficient at 1, whichever order d it occurs at. It also allows either of the two families to be the sole family in a hypothetical tiling.

## 3. Same diagonal for any odd square

Let n≥3 be odd. Assume n congruent n-cell E/N paths tile the n×n square, each with one cell in each of n consecutive layers of the physical q₊ form. The argument also applies with the single q₋ direction by reflecting the square. These assumptions hold after part 2 with n=p. In this part the paths may use any signed-permutation pose that maps their distinguished diagonal to this same physical diagonal.

Every normalized q₊ profile is Q_n. If A(t) records starting layers, the board identity is Q_n(t)² = A(t)Q_n(t) in the integral domain Z[t]. Hence A=Q_n, and there is exactly one tile T_k with starting layer k for each 0≤k<n. T_k occupies layers k,…,k+n−1. All paths meet the middle layer n−1. Define π(k) as their rank there in increasing x coordinate. A pair active on two successive layers cannot reverse its strict x-order: each x coordinate changes by 0 or 1, so an integer difference cannot change sign without reaching 0. Equality would give the same cell since x+y is fixed. Therefore their relative order is that of π throughout their common layers (an interval containing n−1).

For 1≤d≤n−1 let w_k(d) be T_k's increment of x between layers k+d−1 and k+d. Consider two indices k<l.

* At the transition from layer l−1 to l, the active label set increases from {0,…,l−1} to {0,…,l}. The x slots increase from [0,l−1] to [0,l]. Removing the new path from the order leaves the old order unchanged; exactly the paths with rank above that of T_l gain one x slot. In particular w_k(l−k)=1 if and only if π(k)>π(l).
* At the transition from layer k+n−1 to k+n, the active labels decrease from {k,…,n−1} to {k+1,…,n−1}. The x slots change from [k,n−1] to [k+1,n−1]. The paths before T_k in rank keep their local rank after removal, and their leftmost slot has moved right by one. Those after T_k have their local rank lowered by one, cancelling the movement of the leftmost slot. Thus w_l(n−(l−k))=1 if and only if π(l)<π(k).

Both slot statements follow from the exact square-layer interval [max(0,h−n+1), min(n−1,h)]. The end layers in these two comparisons are in range because l≤n−1 and k≤n−2. The two displayed bits are equal. Rewriting for either direction of an unordered pair gives, for every k and 1≤d<n,

    w_k(d) = w_{(k+d) mod n}(n−d).                         (1)

Indeed for k+d<n it is the comparison just proved with l=k+d; for k+d≥n it is the comparison for the ordered pair ((k+d) mod n,k) with difference n−d.

A signed permutation that preserves q₊ up to sign is I, coordinate swap, −I, or the negative of coordinate swap. Reading the steps in increasing q₊, these give respectively the original word, complement, reversal, and reversed complement. So the exclusive-or δ=w_k(1)⊕w_k(n−1) is independent of k. From (1) with d=1,

    w_{(k+1) mod n}(1)=w_k(1)⊕δ.

Going around the odd cycle of n labels gives δ=0. Thus every w_k(1) is the same bit. In particular for k=0,…,n−2 the comparator [π(k)>π(k+1)] is constant, so π is strictly increasing or strictly decreasing. For every k<l, the same two rank formulas then give the same bit for w_k(l−k) and w_l(n−(l−k)). Every bit w_k(d) belongs to one of these formulas, as the two cases of (1) show. Hence all bits are 0, or all are 1, and the paths are straight. This proves part 3, and part 2 finishes the assertion for the odd prime.

The congruence condition matters in part 3: arbitrary middle permutations can give monotone fillings by noncongruent paths. Oddness matters as well; the cyclic XOR can alternate on an even cycle.

## 4. Scope and checkable audit

- The result excludes maximal Manhattan diameter p−1, not all p-ominoes; tiles of smaller diameter remain outside. The proof permits every rotation and reflection, not just the original pose.
- For an explicit distinction from the official long-width subcase, the n-cell alternating E/N word for odd n has axis widths both (n+1)/2 and diameter n−1. The long-width requirement for these widths would have d=(n−1)/2 and 2d²+6d<n, which is false for odd n≥3. At p=13 this word has width 7, not 11. This is a family of excluded candidate shapes, not a proposed tiling.
- The attached program reconstructs every middle-layer permutation at n=3,5,7,9 as an actual square partition. It checks increments, all rank comparisons, wrap-around equations and congruence by its four-word orbit. Separately it enumerates all nonconstant path words at the indicated odd primes, verifies square projection counts, groups the actual eight coordinate transforms, and checks Taylor expansion against synthetic division for both g and g*, with separate enumeration of mixed pose-count feasibility. This is finite debugging evidence for the paper argument, not the source of the all-p theorem.
- Public statement: [MathOverflow 487157](https://mathoverflow.net/questions/487157/is-there-only-one-way-to-dissect-a-p-times-p-square-into-p-congruent-p-omi). Official [statement and exact remaining leaf context](https://github.com/lefttosolve2/open-math-agents/blob/dd582da0354c908da6bd1578390fad9f6008147d/reductions/mo-487157.R3.H2.R1.lean). On the checked main dd582da0354c908da6bd1578390fad9f6008147d, the exact proof and further reduction of mo-487157.R3.H2.R1.H3 were absent. The already covered long-width, p≤3 / p=5,7, and p=13 width 11 work is separate. Official open file preflight checked #388242, #299163, #339263, #276665, #299133, #338402; no exact H3 proof or reduction among their changes. No assertion of literature priority or of settling the official leaf.
