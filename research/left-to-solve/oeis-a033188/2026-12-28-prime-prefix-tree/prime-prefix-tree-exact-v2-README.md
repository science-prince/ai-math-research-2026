# Exact finite prime witnesses for A033188.R1.H2.R1.H2

Scope: reproducible mathematical computation, not Lean kernel, not an
official result, and not the infinite claim. Credit the earlier Gap21
next-prime multiplier bridge. This scan directly requires prime q,
unlike the older native cap1000 AP-compositeness scan which could use a
composite divisor at its last step.

Run the adjacent JavaScript source with Node and an upper cap:
node prime-prefix-tree-exact-v2.js 10000000

1. The ordinary Eratosthenes sieve enumerates exactly all primes
P_0,...,P_{m-1} through the cap plus 1024. We consider every p in
(199,cap], and all selected later primes lie within this list. A full
product tree stores, as BigInts, the products of disjoint prime ranges.
If a node range has product M and incoming prefix remainder R, its
left child passes R mod M_L, while its right child passes
(R mod M_R)(M_L mod M_R) mod M_R. Induction from the root prefix 1
proves that leaf q=P_t receives D_q mod q, the primorial strictly before q.
A second, independent arithmetic implementation directly multiplies
prefix residues mod q on 1,263 checked leaves, including dense small
tests and dispersed leaves through the end of the list.
2. For p=P_i and q=P_t, t>i, let R_{i,t}=D_q^{-1} ∏_{i≤a<t} P_a
mod q. Since D_q=D_p∏_{i≤a<t} P_a and all those factors are invertible
mod q, this is D_p^{-1} mod q. All modular products outside the BigInt
tree multiply numbers strictly below Qmax<2^26; they are exact safe
integers below 2^52. Extended Euclid computes inverses, which all exist.
3. A multiplier j∈[1,p-1] fails the exact prime witness q iff some
s∈[1,q-p] obeys sD_pj≡p (mod q). Since j,s,D_p are units, this is
equivalent to j = least positive residue of p R_{i,t} s^{-1} mod q
for some such s. The first successor's bad set is enumerated by all
those s, filtering to 1≤j<p. It contains every multiplier not
already covered. Independently, a direct small-row code enumerates
s for each individual j and confirms 121,116 comparisons. For each
surviving j and later eligible q, compute its unique positive s as
p R_{i,t} j^{-1} mod q. Delete j from the live set exactly when
s>q-p. Therefore the successive live sets are exactly the intersection
of the bad sets, not probabilistic samples. When the set is empty
every j has a tested witness. Program assertions ensure all used q
are <2p and hence <p+D_p: D_p≥p for p≥5 by factoring D_p-1 if D_p<p.
The prime condition and lower bound p<q come from the ordered sieve.
4. The output counts pairs \sum_{p}(p-1), although only the first
successor's smaller bad sets need explicit scans. The observed
maximum of three successors is a finite fact, not asserted beyond
the cap. Example requiring three: p=211, j=30, first two tested
primes 223 and 227 fail for this j, and q=229 works. The reported
max-gap q is the largest q-p among the minimally needed prefix
endpoints, not the minimal gap over every individual witness.

Observed Node transcript: 664,533 prime rows; 3,203,324,325,596 pairs
covered; 9,999,648 explicitly surviving first-prime candidates, all
removed; 664,284 rows finish after two successors and 249 after
three; no failures. Max tested necessary gap 200, p=8,917,463 and
q=8,917,663. Arithmetic script and output are frozen with independent
SHA256 values; the finite native Lean experiments are separate.
