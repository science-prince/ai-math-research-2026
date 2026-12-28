# An actual obstruction to the two-sided mixed *central mass* bound

This concerns OEIS A109385, not a counterexample to the full conjecture.
The two-layer same-side theorem cannot simply be imposed independently on
both central boundaries: the proposed universal upper bound W(n,a,b) for
the central support is itself false when both sides are modified.

Take n≥3, w=⌊n/3⌋, a=⌊(n+1)/3⌋, c=⌊(n+2)/3⌋, b=a+w=n−c.
Fix one coordinate i. Let all vertices of ranks a−1 and b+1 and of the
strictly middle ranks a+1,…,b−1 be true. At rank a require i absent;
at rank b require i present. All other vertices are false.

On the remaining m=n−1 coordinates, write F0 and F1 for the restrictions
with i fixed to 0 and to 1; the stated ranks now count only the remaining
coordinates. Then their true rank intervals are exactly:

* F0: [a−1,b−1] and the isolated singleton rank {b+1} if b+1≤m;
* F1: the isolated singleton rank {a−2} if a−2≥0, and [a,b];
* F0∧F1: [a,b−1].

The isolated intervals are separated by a false rank and do not intersect
the opposite restriction. Each maximal face contained in F0 is maximal
after fixing i=0 and cannot be extended to make i free: its rank-(a−1)
bottom (or isolated rank b+1) is absent from F1. Similarly, the rank-b
head or isolated rank a−2 makes every maximal face of F1 stay prime
with i fixed to 1. Primes with i free are exactly lifts of the primes
in F0∧F1. These three disjoint classes are exhaustive: fixed-coordinate
primes must project to primes of their cofactor, and free-coordinate
primes must project to primes of the intersection.

Writing W(n,l,h)=n!/[l!(h−l)!(n−h)!], the prime count is exactly

    W(n−1,a−1,b−1) + W(n−1,a,b) + W(n−1,a,b−1)
      + binom(n−1,a−2) + binom(n−1,c−2)
    = W(n,a,b) + binom(n−1,a−2) + binom(n−1,c−2).

The three ratios of long contributions to W(n,a,b) are a/n, c/n, w/n;
binomial coefficients with negative lower index are zero. For n≥4 the
extra term is strictly positive, so the two-sided central W claim fails
with an actual coherent global truth table, not merely a local test.

Nevertheless, flipping coordinate i turns the three long contributions
back into the ordinary full band [a,b]. The extra family becomes an
isolated low rank a−2 of vertices avoiding i and an isolated high rank b+2
of vertices containing i; both separating ranks a−1 and b+1 are empty.
Indeed, after the flip, each old isolated projection vertex moves to the
opposite i-cofactor, whereas the two cofactor broad bands are swapped.
Thus the small additional counts are paid by the usual symmetric tail
budget, and the example lies in the previously proved signed intact-band
regime. In particular it is not a new equality case up to coordinate
negation for n≤6, and it is not a genuinely nonorientable H2 counterexample.

For n=3,4,5,6 both tail caps a−2 and c−2 are either −1 or 0, so the
displayed count equals the full symmetric optimum S(n). For n≥7 one
cap is ≥1; then binom(n−1,k)<binom(n,k)≤B_n(k) for that cap, and the
other tail never exceeds its B_n budget. Consequently the construction
is strictly below S(n) in all n≥7. Any successful unrestricted two-sided
theorem must keep the tail budget or otherwise avoid comparing the whole
modified center only to W.

## Smallest case and equality witnesses

Take i=0 and let {1,2,3} be the other coordinates for n=4, a=1,b=2.
The true sets are ∅; every singleton other than {0}; the three pairs
{0,1},{0,2},{0,3}; and all four triples. These have truth-rank counts
(1,3,3,4,0), so the function is not rank-symmetric. The three prime
classes (fixed i=0, fixed i=1, i free) have (4,6,3) faces, totaling
13 > W(4,1,2)=12 but exactly S(4)=13. In n=3 the same construction
has no bonus, so this is its smallest central-mass violation.

The n=5 and n=6 witnesses have truth-rank counts (0,5,6,6,5,0) and
(0,6,10,20,10,6,0). Their three prime classes count (13,13,6) and
(31,31,30), giving 32 and 92 exactly. Each is not rank-symmetric in
the displayed coordinates, and each becomes a symmetric optimizer
after the one coordinate negation.
