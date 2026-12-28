# Same-boundary two-layer mixed theorem (one side)

A109385, paper theorem and exact finite replay; not an official proof or a
claim about the unrestricted asymmetric case.

Let n≥3 and let a,w,c≥1 satisfy n=a+w+c, w≤a≤w+1, w≤c≤w+1, |a−c|≤1. Put
b=a+w. Let F have no true vertices outside [a−1,b], have every vertex
of ranks a+1,…,b true, and take arbitrary, mutually unrelated truth at
ranks a−1 and a. Then the prime count satisfies

    P(F) ≤ W(n,a,b) = binom(n,a) binom(n−a,w).

In particular, *arbitrarily large simultaneous deletion at rank a and
addition at rank a−1 on the same side* cannot improve the whole balanced
central band. The inequality is strict as soon as at least one rank-a
vertex is deleted. If none is deleted, equality holds only for no
rank-(a−1) additions, or for a=w+1 and *every* rank-(a−1) vertex added.

Proof. As usual, a face [u,v] is the interval of sets between u⊆v; its
lower and upper endpoints are u and v. It is maximal exactly when every
unit extension deleting a bit of u or adjoining a bit to v fails. Let
D be the set of false rank-a vertices and T the set of true rank-(a−1)
vertices. For z∈T, put

    E_z = {i∉z : z+i∉D},     d_z = |E_z|.

A face with lower endpoint z is true exactly when its head is at most
rank b and all its free coordinates are in E_z: the only additional
truth tests below rank a+1 are z and its immediate neighbors in the
face. No lower extension at z is possible. Its maximal faces thus have
head rank b if d_z≥w+1, one face per (w+1)-subset of E_z, and otherwise
one short face [z,z∪E_z]. Let L and J be the numbers of long and short
primes in these classes.

A true face with lower endpoint of rank ≥a can be extended upward as
long as its head rank is <b, since an upper extension adds only ranks
≥a+1. It cannot be prime if its lower rank is ≥a+2: deleting any fixed
one then only introduces ranks a+1,…,b−1. So those primes all have
head rank b and bottom rank a or a+1.

Begin with all W(n,a,b) old pairs (u,v) of ranks (a,b).
Exactly |D| binom(n−a,w) are no longer true. Among the other old pairs,
let X be the number that fail maximality (equivalently, that have some
lower extension to z∈T). Every long new prime contains exactly w+1
old faces of ranks (a,b) with its same head and a bottom formed by
adjoining one of its w+1 axes. All w+1 old faces contribute to X. A
given old face contributing to X occurs in at most a such incidences,
since its lower rank-(a−1) subset can only be one of a deletions
from its bottom, and its head is fixed. Thus

    (w+1)L ≤ aX.

The remaining new primes have lower rank a+1 and head b. Write K for
their number. Such a bottom y qualifies exactly if all a+1 rank-a
subsets of y are in D: each possible lower one-bit extension adds
its one rank-a vertex and otherwise only full interior ranks. Count
incidences between these bottoms and D. A deleted rank-a vertex lies
in at most n−a such bottoms. Every bottom has binom(n−a−1,w−1) heads.
Consequently, writing C=binom(n−a,w),

    K ≤ [w/(a+1)] C |D|.

For every short prime, d_z≤w. Each corresponding z therefore has at
least n−a+1−w=c+1 immediate neighbors in D. Each member of D can
contain at most a potential such z, so

    J ≤ [a/(c+1)] |D|.

The prime classes (retained old, long, short, raised bottom) are
exhaustive and disjoint even when w=1, where a raised bottom equals its
head. Combining estimates,

    P(F) = W(n,a,b) − C|D| − X + L + J + K
         ≤ W(n,a,b) + (a/(w+1)−1)X
           − [(a+1−w)C/(a+1) − a/(c+1)] |D|.

The X term is nonpositive. Fixing w−1 of the w coordinates gives
C=binom(w+c,w)≥c+1. If a=w then
(a+1−w)(c+1)^2≥(a+1)^2>a(a+1). If a=w+1 then
(a+1−w)(c+1)^2≥2a^2>a(a+1), since a≥2. This proves the coefficient
of |D| is strictly negative whenever |D|>0.

If D is empty, J=K=0. If T is nonempty, then there is a long prime
because n−a+1≥w+1, so X>0. When a<w+1 this is strict by its
coefficient. When a=w+1 the only way to attain equality is that every
old pair counted in X occurs in exactly a long-prime incidences. In
particular, if z∈T and z′ differs from z by one exchange, u=z∪z′ has
rank a. Choose any rank-b v containing u. The incidence with [z,v]
forces [z′,v] too, hence z′∈T. Connectivity of the Johnson graph on
rank-(a−1) sets follows by replacing each element of z\z′ in turn
with an element of z′\z, so T must be the entire rank. Conversely
with no deletions and empty T the old band is unchanged; with full T
the band is [a−1,b], whose score is a/(w+1) times its original score.
This is 1 exactly when a=w+1.

## Arbitrary separated tails

If the full function additionally has arbitrary tails strictly below
rank a−2 and strictly above rank b+1, with ranks a−2 and b+1 false
whenever present, the total score is ≤S(n). No all-true cube crosses
either false separator. The low-tail standalone cap is a−3≤a−2; the
reflected high-tail cap is c−2. The independently established sharp
arbitrary low-support bound B_n applies because n≥3k+1 at these caps.
Hence the total is at most W(n,a,b)+B_n(a−2)+B_n(c−2)=S(n), the exact
symmetric optimum. Reflection gives the analogous theorem for a locally
full lower side with two changed upper ranks.

This argument by itself does not permit changes on the other central
side as well, or allow arbitrary unseparated tails. It uses literal
false ranks to split the tails, not a relaxed density condition.
