# Exact optimum with one distinguished coordinate and arbitrary symmetric cofactors

Scope (A109385): a full-dimensional **restricted** theorem, proved below
by a finite exact dynamic program and an independent asymptotic argument.
Not the unrestricted H2, not yet a Lean or official checker result.

## Statement

Choose one coordinate i of a Boolean n-cube. Suppose that F restricted
to i=0, and separately to i=1, each depends only on the Hamming weight
of the other n−1 coordinates; the two rank profiles can be completely
unrelated. Then F has at most S(n) prime faces, where S(n) is the optimal
score among fully symmetric n-variable functions. Equality holds exactly
when F is a symmetric optimum, possibly after negating coordinate i.
In particular the value S(n) is attained. The n=0 case is immediate.

Write W_m(l,h)=m!/[l!(h−l)!(m−h)!] for 0≤l≤h≤m, where m=n−1.
Write M_m=max W_m(l,h), a multinomial coefficient with all three
components differing by at most one. The maximum and its exact equality
condition follow by repeatedly moving a unit from a component at least
2 larger than another; each such transfer increases the weight by a
factor q/(r+1)>1.

## 1. Cofactor scoring and finite exact recurrence

Let f_0,f_1 be the two binary profiles on projection ranks 0,…,m. Every
maximal consecutive true run [l,h] of a rank profile contributes exactly
W_m(l,h) prime faces: its true cubes are intervals of subsets, each
rank between its endpoints occurs, and any smaller interval within the
same run extends until its endpoints have ranks l,h. Primes of F fall
into these three disjoint types:

1. i fixed to 0: each prime of f_0 that is not entirely true in f_1.
2. i fixed to 1: the dual case.
3. i free: the lifts of all primes of f_0∧f_1.

A prime with i fixed projects to a cofactor prime or else a cofactor
extension is available; it is then blocked at i exactly when its full
projected face is not true in the other cofactor. Since all its ranks
l,…,h occur, a fixed cofactor run contributes either all W_m(l,h)
such faces, or zero, in the latter case because it is contained in a
true run of the other cofactor. The free type has no i-extension and
maximality is exactly maximality in the intersection.

Scan projection ranks k=0,…,m and finally process a forced (0,0) at
k=n. The state contains just the two run starts x,y (−1 for closed)
immediately before reading k. If a cofactor stays true, keep its
start if already open, otherwise start at k; if it becomes false, its
new start is −1. A previously open run closing at k has end k−1.
It is suppressed precisely when the other run is open at k−1 with
start no later than its start: that condition says the other
profile is true throughout it. A previous intersection run closes
when x,y≥0 and either cofactor closes, and its start is max(x,y).
Hence add W_m(x,k−1) when the first cofactor closes and
(y<0 or x<y); similarly add W_m(y,k−1) for the second; and add
W_m(max(x,y),k−1) if the intersection closes. Every prime contribution
is counted precisely once. No other information can affect any later
transition, so induction on k proves the best-score dynamic program
and its count of maximizing profiles (sum of predecessor counts on
ties). It uses O(n³) states/transitions per dimension, O(n²) live
space, and exact integers only.

The accompanying runnable certificate performs these transitions for
every n=1,…,128. It checks the value against the existing exact greedy
symmetric value, and independently enumerates all symmetric maximizing
rank profiles by their last run, verified by symmetric interval DP.
The corresponding cofactor profiles and their swapped versions are
distinct after deduplication and each attains the maximum by coordinate
negation; their count equals the DP count, proving the equality
classification for these dimensions. A separate literal ternary-face
check enumerates all cofactor profiles for n≤6. Only n<120 is required
from this certificate; the following argument is infinite.

## 2. A quantitative crossing-triple maximum

For nonnegative A,B,C with A,C≥1 and A+B+C=m, suppose two centered
runs cross strictly, with respective endpoints [A−g,A+B] and
[A,A+B+t], where 1≤g≤A and 1≤t≤C. The intersection is [A,A+B].
The three scores, in multinomial coordinates, are

    W(A,B,C) + W(A−g,B+g,C) + W(A,B+t,C−t).

Their sum is at most M_n. Equality occurs exactly for g=t=1 with
(A,B+1,C) balanced, and in every other case the sum is at most

    M_n − M_n/[n(n+1)].

Proof: first maximize each arm independently over its positive length,
calling the resulting sum G(A,B,C). Successive ratios for the A arm
from length s to s+1 are (A−s)/(B+s+1). If A−B≤3 its maximum is
attained at length 1 (allowing a tie at length 2). Likewise for C.
When max(A,C)−B≥4, take A=max(A,C) by reflection. An A-arm maximizer
has length at least 2 since its length-2 score strictly beats length 1.
Replace (A,B,C) by (A−1,B+1,C); that arm can keep its exact old
shape by shortening its length one unit. For the C arm choose
t=max(1,floor((C−B)/2)), a maximizer by its successive ratios
(with t≤C). Then B+t+1≤A: if C−B≤1 use t=1; otherwise
t≤C−B−1 and C≤A. Keeping t therefore multiplies that arm's value
by A/(B+t+1)≥1. The intersection term strictly increases by the
ratio A/(B+1)>1. Thus G strictly increases under the replacement.
Iterate; B increases each time, so we reach max(A,C)−B≤3. There
the two unit arms and intersection add by multinomial Pascal to
W_n(A,B+1,C), proving the upper bound.

For the gap, if the terminal n-shape is not balanced, one balancing
unit move increases its weight by a ratio at least 1+1/n. Hence its
weight is at most n/(n+1) times M_n. If there was a transfer and
the terminal n-shape is balanced, consider the last transfer, with
A−B≥4 before it (or the reflected version). The terminal intersection
term is (B+2)M_n/n. Its increase on that transfer is this quantity
times (A−B−1)/A, at least 3M_n/n². The other two arm maxima were
nondecreasing. Finally, if there was no transfer and the n-shape is
balanced, then A,C≤B+2 and any arm of length ≥2 loses at least
1/(B+2) of its unit score (all subsequent ratios are even smaller).
The unit A score is AM_n/n and the unit C score is CM_n/n.
Every stated deficit is at least M_n/[n(n+1)]. This also proves the
exact equality condition.

## 3. Uniform tail estimates, with six exact bases

For k≤floor(m/2), set

    T_m(k)=binom(m,k) binom(k,floor(k/2)).

Any collection of disjoint true runs ending at ranks ≤k has total
score at most Σ_{j=0}^k T_m(j) ≤3T_m(k) when m≥2. There is at most
one run per possible end rank; within that rank the maximal bottom
choice is the central binomial coefficient. Successive downward
ratios T_m(j−1)/T_m(j)≤2/3 for 1≤j≤floor(m/2): the first binomial
factor has ratio ≤1, the central factor has ratio 1/2 for even j and
at most 2/3 for odd j≥3; for j=1 the total ratio is 1/m≤1/2. Reflect
for the upper side. Thus across all three lists in §1, when each
median-containing run is set aside (or omitted if it contributes
zero), the combined residual is ≤18T_m(floor(m/2)). More generally
when all remaining lower and reflected upper caps are ≤k we have the
same 18T_m(k) bound.

For n≥120, w=floor(n/3), m=n−1, we use

    18 (w+1) T_m(floor(m/2)) ≤ M_m,                         (A)
    18 n(n+1) T_m(w+1) < M_n.                               (B)

Here are exact forward induction bounds; the six initial rungs
n=120,…,125 and all rational constants are checked in the accompanying
short exact script. For (A) compare T_m(k)/M_m across m→m+6.
The three factorial arguments of T_m(k) are m−k, floor(k/2),
ceil(k/2); their increments are 3,1,2 in some order on the last two.
Every factor in the first group of three is at least (m+2)/2;
each in the other three is at least (m+1)/4. The six multiplying
factors in the balanced factorial denominator of M_{m+6} have mean
m/3+3/2. By AM−GM, the ratio of normalized tails is at most

    (512/729) ((m+9/2)^2/[(m+2)(m+1)])^3
    ≤ (512/729)(247/240)^6 < 9/10     (m≥119).

Multiplication by (w+3)/(w+1) for the w+1 normalization grows by
at most 43/41; the combined ratio is <1. This proves (A).

For (B), k=w+1 advances by 2 under n→n+6. The three factorial
arguments of T_m(k) increase by 4,1,1; the first group's multiplying
factors are at least 2n/3−1 and the other two are ≥n/6. The six
factors in the balanced factorial denominator of M_{n+6} have mean
n/3+3/2. The remaining factorial ratio (from rising n vs m) equals
n/(n+6)<1. Thus the ratio of T_m(k)/M_n is bounded by

    (1/4) (1+(9/2)/n)^6/(1−(3/2)/n)^4
    ≤ (1/4)(249/240)^6(80/79)^4 < 1/2    (n≥120).

The normalization n(n+1) grows by at most (126·127)/(120·121)<2,
so (B) also propagates strictly. Monotonicity of the elementary rational
factors follows from 1/(n+c) decreasing; no truncated numeric checking
is being used beyond the six exact initial cases.

## 4. Proof for every n≥120

Assume P(F)≥M_n or there is nothing to prove. Split each of the three
lists from §1 into its median-containing run (if contributing) and
other runs. For the upper tail of an interval avoiding the median
rank floor(m/2), reflection gives cap ≤floor(m/2); so the coarse
bound above applies even when that list has no central run.
Since M_n/M_m is respectively 3, 3−2/(w+1), 3−1/(w+1)
according to n mod 3, (A) forces the three central terms to sum to
at least (3−3/(w+1))M_m. No one term can exceed M_m. In particular,
all three are present, and none can be below (1−3/(w+1))M_m.

In any shape contributing that much, all three components are ≤w+2.
With a component q≥w+3, the other two can only increase the weight
if they are balanced. The resulting ratio to M_m is nonincreasing
in q (the successive ratio is ceil((m−q)/2)/(q+1)≤1). At q=w+3,
the three cases m=3w−1,3w,3w+1 give
w(w−1)^2/[(w+1)(w+2)(w+3)],
w²(w−1)/[(w+1)(w+2)(w+3)], and
w²/[(w+2)(w+3)] respectively. Each is at most the last, which is
strictly less than 1−3/(w+1) since
(w−2)(w+2)(w+3)−w²(w+1)=2w²−4w−12>0 for w≥40.

The two central cofactor runs both contain the median; they cannot
contain one another because a contained run would be suppressed in
§1. Thus, exchanging their roles if needed, they are the strictly
crossing runs of §2. Their intersection is the central intersection
run. All other lower or reflected upper runs, in each list, have cap
≤w+1 (indeed ≤w, since distinct true runs are separated by a false
rank and both margins are ≤w+2). By (B), their total contribution
is <M_n/[n(n+1)]. By the crossing-triple gap, P(F)≥M_n is only
possible in the unit-arm balanced case.

After possibly negating i, the two central projected runs are
[a,b]=[A,A+B+1] for i=0 and [a−1,b−1] for i=1. Hence the full
n-cube in this orientation has an intact, complete central band
[a,b]. Both separating ranks a−1 and b+1 are false: each of their
two projection ranks lies immediately outside the corresponding
maximal run. Outside the separators are two independent tails.
The balanced shape (A,B+1,C) has margins a=A and n−b=C at most
w+1. Thus each nonnegative tail cap k=a−2 or C−2 has n≥3k+1.
The independently proved sharp support inequality gives a total of
at most M_n+B_n(a−2)+B_n(C−2). This number is attained by a
symmetric function with this central band and independent symmetric
greedy tails. Whether or not this particular balanced shape is the
global best among symmetric profiles, this total is no greater
than S(n). This proves the upper bound.

## 5. Equality only for symmetric functions up to negating i

The finite certificate establishes this for n≤128. For n≥120,
P(F)=S(n) forces both isolated tails to attain their exact B_n
caps, as otherwise the bound of §4 is strict. The arbitrary
low-support proof (sharp truncated tails, §3) gives a strict
coefficient <1 in charging all intermediate heads to the deficit
in rank-k heads for every k≥2 and n≥3k+1. If the optimum B_n(k)
is attained, this deficit must be zero, since the remaining low
heads are at most B_n(ceil(k/2)−2). Therefore each rank-k head b
has exactly the largest antichain number of maximal faces with
that head.

For each b, the lower endpoints form an antichain in the k-cube.
Equality in LYM implies it is an entire middle rank: only middle
ranks can occur at full size; if k is odd, the regular bipartite
inclusion graph between the two tied middle ranks is connected.
Indeed any two lower-layer vertices can be joined by successive
one-element exchanges, each using their union in the upper layer.
In a regular connected bipartite graph, any selected subset of one
side with its neighbor set of equal size must be empty or entire
side (edge-count equality leaves no edges to its complement).
This proves that no mixed middle-rank antichain has full size.

Thus each head b has a complete true terminal band with lower
endpoint rank r_b equal to one of the middle ranks; its preceding
rank is entirely false inside b, since one true vertex there could
extend to a smaller bottom of a cube with head b. The two choices
when k is odd must agree between any two k-sets related by one
exchange: their intersection has k−1 elements, hence contains
a vertex at the lower middle rank, whose truth would differ if
their choices differed. The Johnson graph of k-sets is connected
by exchanges, so r_b is independent of b. All vertices of ranks
r_b,…,k therefore are true, and rank r_b−1 is all false.
Below that separator the low tail is independent, supported within
ceil(k/2)−2, and attains its own B_n(ceil(k/2)−2); apply induction.
For k=0 equality means the empty set is true. For k=1 with n≥4,
the score n requires all n rank-one vertices true whether or not
the empty set is true. Thus every B_n optimizer is symmetric.
The reflected right tail is likewise symmetric, proving the
equality claim for F.

Only one coordinate may be distinguished: this proof does not
control arbitrary within-layer patterns even of two cofactors, so
does not imply unrestricted H2. It uses the existing exact
symmetric formula and sharp arbitrary isolated-tail theorem;
the contribution here is the cofactor recurrence, crossing-triple
gap, and whole one-coordinate-invariant class.
