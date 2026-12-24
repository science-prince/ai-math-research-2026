# A259544 — the irredundant sorted-gap collision arrangement

Private research stage, 2026-12-24. This is not the original asymptotic lower
bound or a stock Left to Solve proof. In the original 120-item queue this is
Find a Proof #8. The OEIS definition and prior work concern the smallest
possible maximum of a positive integer set with all nonempty subset means
distinct. Here we classify its equality hyperplanes and exactly prove that
each active one is indispensable on the unbounded positive integer cone.

## 1. Normal form and the active cone

Let x_1 < ... < x_n and put g_i=x_{i+1}-x_i>0. Nonempty distinct subsets
A,B of [n] with sizes k,l have equal means iff w·x=0, where
w=l 1_A-k 1_B. The coefficient sum is zero, and w is nonzero because
A△B is nonempty. Dividing by the common gcd does not change the hyperplane.
The substitution of the gaps gives w·x=∑_{i<n} r_i g_i, where
r_i=∑_{j>i}w_j. This map is invertible between the zero-sum coefficient
space and the gap-normal space: w_1=−r_1, w_i=r_{i−1}−r_i for
1<i<n, and w_n=r_{n−1}. Hence it preserves primitive rows, support
distinctions before taking gaps, and distinct directions modulo sign.

A normal is active exactly when r has both signs, equivalently the proper
prefix sums of w have both signs. A one-sign nonzero r cannot vanish at
strictly positive g. If r has both signs, let P be the sum of its positive
entries and N be the sum of the absolute negative entries. Assign g_i=N
at positive entries, P at negative entries and 1 at zero entries. Then
g is a positive integer point at which r vanishes. Section 4 strengthens
this to a point where no other active direction vanishes.

## 2. Classify the primitive directions and tie multiplicities

Let X=A\B, Y=B\A, Z=A∩B. An equal-size pair cancels its common elements,
giving the disjoint pair X,Y of equal size. If A is properly contained in B,
the equality is equivalent to mean(A)=mean(B\A); the symmetric nested
case is the same. If Z is empty, the pair is already disjoint.

Consequently there are exactly two disjoint classes of primitive directions.

* **Disjoint split.** Choose an unordered split X,Y of the support into
  two nonempty parts. The coefficient directions are
  |Y|1_X−|X|1_Y, normalized to be primitive. The support and its
  partition are recoverable from the two signs. If |X|≠|Y|, the full
  preimage consists of the disjoint pair and the two nested pairs with
  X∪Y. If |X|=|Y|, the equal-size pairs are
  (X∪I,Y∪I) for every I in the complement of the support, including
  I empty, and there are still two nested pairs. Thus the multiplicity
  is 3 or 2^(n−s)+2, respectively, where s is the support size in vertex
  coordinates. No equal-size pair yields a direction with unequal
  absolute coefficient levels, because it gives primitive levels ±1.
* **Crossing triple.** X,Y,Z are all nonempty and, after taking k<l,
  |X|<|Y|. Put p=l/gcd(k,l), q=k/gcd(k,l), so p>q>0. The respective
  primitive coefficients are p,−q,p−q. They are distinct and recover
  the three subsets, since the sign with exactly one level is the
  negative sign of this normal. The gcd is 1 because both p and q
  occur. Such a direction comes from exactly one unordered pair and
  is distinct from any disjoint-split direction.

Away from intersections with distinct hyperplanes, the counts above are
therefore the exact numbers of **unordered pairs** of nonempty subsets
with equal means (not the number of tied means). In particular a single
disjoint-split direction can force several pairs at once.

For any specified s-element support, the number H_s of primitive
directions, before testing the order of its elements, has the closed form

    H_s = (3^s − 2^(s+1) + 1 − E_s)/2,
    E_s = ∑_{1≤a≤floor((s−1)/2)} binom(s,a) binom(s−a,a).

There are (2^s−2)/2 disjoint splits. There are 3^s−3·2^s+3 ordered
partitions into three named nonempty parts; E_s of them have |X|=|Y|.
On the rest, interchanging X,Y has no fixed point and selects exactly
one with |X|<|Y|. Adding the two counts yields the formula. The total
number of primitive directions in n coordinates is ∑ binom(n,s) H_s.

## 3. Independent exact count of active directions

On a fixed s-element support, read its positions in increasing order.
Write a=|X|, b=|Y|, c=|Z|; for disjoint splits c=0, a≤b, and
for crossing triples c≥1, a<b. Take the (not necessarily normalized)
step levels u=b+c, v=−a−c, w=b−a. For a disjoint split u=b,v=−a and
there are no w steps. The step sum of any resulting word is zero.
Zeros at positions outside the support do not change whether the partial
sums have both signs.

Let F(i,j,k) count words with i,j,k steps, all of whose prefixes are
nonnegative. It is 0 when iu+jv+kw<0, 1 at (0,0,0), and otherwise is
F(i−1,j,k)+F(i,j−1,k)+F(i,j,k−1), omitting predecessors at zero
coordinates. This follows by removing the last step, including the test
at the endpoint. Reversing a zero-sum word negates its partial sums in
opposite order; so there are equally many nonpositive and nonnegative
words. The two classes are disjoint because a nonempty word of these
steps has a nonzero first step. Thus the number of active directions
for this size tuple is

    [multinomial(s;a,b,c) − 2F(a,b,c)] / e,

where e=2 only when c=0 and a=b, since sign duplication then swaps X and
Y without changing the size tuple. In all other cases e=1. Summing
over size tuples gives G_s. The active number in n coordinates is
∑ binom(n,s) G_s. The recurrence needs no enumeration of actual candidate
integer sets or all subset pairs; it depends only on step sizes.

The two routes in replay.py agree on every support size for n=3..8.
For n=7 there are 4,613 directions and 2,763 active ones. For n=8
there are 20,581 directions and 13,269 active ones. Among those active
n=8 rows, 11,546 isolate one tied pair, 1,513 isolate three pairs,
140 isolate six pairs and 70 isolate eighteen pairs.

## 4. Irredundancy over positive integers, with a constructive bound

Fix one active r in d=n−1 gap variables, and choose pivots p,q with
r_p>0>r_q. Use the balanced vector −r_q e_p+r_p e_q, and for each
other coordinate i use −r_q e_i+r_i e_q if r_i>0, −r_i e_p+r_p e_i
if r_i<0, or e_i if r_i=0. All vectors are nonnegative integral
vectors in ker r. They are independent: each nonpivot coordinate
is supported by exactly its own vector with a nonzero coefficient;
then the pivot vector is nonzero. Thus these d−1 vectors span ker r
over the reals and every coordinate appears positively somewhere.
Normalizing any vector by its positive gcd is optional.

Let M be the total number of active primitive directions. Take a
linear combination of this basis with each coefficient in {1,...,M}.
It is a positive integer gap vector. Each other normal gives a
nonzero linear form in the basis coefficients, since restrictions
would vanish identically only for a proportional normal. Fixing
all but one variable with a nonzero coefficient shows that the
zero set excludes at most M^(d−2) grid points. The union of the M−1
bad sets therefore does not cover the M^(d−1)-point grid. Some such
combination has exactly the fixed hyperplane active, and
span(g)≤2(d−1)M‖r‖∞. Translating to x_1=1 produces a positive integer
set if desired. This proves irredundancy of the hyperplane list
on positive *integer* gaps, not merely positive real gaps.

In the finite independent witness replay, construct integer basis
vectors and try deterministic pseudo-random coefficient vectors in the
larger box {1,...,4M}. Verification is not probabilistic: for each
of all 16,673 active rows at n=3..8, cross-cancel exact fraction
numerators and denominators, count all ties directly, and require
the count to equal the exact single-direction multiplicity. The
chosen row vanishes, and any extra direction would contribute at
least one new pair, so this proves isolation for every fixture.
All witness data are replayable and the serialized rows and witnesses
are sealed by SHA-256. The n=8 witness spans can be far larger than
126; the largest in this replay is 2,114,990. These are not small
diameter optimal-set certificates.

## Verification and open items

MeanCone.lean proves the gap telescoping identity, translation
cancellation, nested/equal-size algebra, one-sign obstruction,
existence of a positive integer zero for a mixed normal and the
balanced-pair algebra, and computes exact count-recurrence values
through n=8 by kernel reduction. The structural classification,
lattice-path correctness and independence/counting argument above
are paper proofs, supported by the independent full subset-pair
enumerator and witness checker, not all formalized in Lean. The
arithmetical declarations were verified at Lean 4.33.1 trust 0; only
propext, Classical.choice and Quot.sound occur, and all displayed
finite DP counts are axiom-free.

The prior Dec 24 Deeper work reported zero sets for fixed maximum
span D=62 and 73 for n=7, four normalized sets at D=74, and zero
sets for n=8 at D=126 using independent finite searches. Credit
that work separately. The official branch cited in the earlier
held records is H1 of #251449 (the n=7,8 lower bound 2^(n−1)), with
other historically open reductions #267084/#311649. The current
availability of those exact branches has not been rechecked while
GitHub is rate-limited. This package does not supply an H1-aligned
kernel-checked finite exclusion or the global divergence conjecture,
and is not an official submission. No mathematical novelty claim
against the complete literature is made.
