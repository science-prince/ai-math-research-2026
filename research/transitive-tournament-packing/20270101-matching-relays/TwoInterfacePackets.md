# Two reversed matching interfaces: matched-packet repair

Companion to Paper.md, on the same N87 problem. This is a theorem for a specified tournament family, not the general conjecture. It applies uniformly to all choices of the tournaments inside the parts.

Let A→B→C→A be the baseline between three parts of odd common size m. On A–B and B–C independently reverse a matching, of sizes a and b. Do not reverse any arc on C–A. Complete both partial matchings to bijections, so that A and C can be labeled via the same m labels as the vertices of B. Thus every flip is a diagonal pair across its corresponding interface. A label is doubled if both its diagonals are flipped; it is empty if neither is flipped. Write o for the number doubled, z for the number empty, and I=3*choose(m,2).

The elementary upper bound is
    ν ≤ I + min(a+b,m) = I+(m−z)+min(o,z).
Every triple with vertices in different parts uses a flipped arc; any other triple uses an internal arc. The second bound on its possible extra contribution is m from the total arc count.

We prove the following.
* For every odd m≥9, there is a packing of I+(m−z)+min(o,z,floor(m/3)) transitive triples. In particular the upper bound is attained exactly whenever min(o,z)≤floor(m/3). At m=7 one may use capacity 1 with this construction, and at m=3 capacity 1 suffices for the exact optimum.
* A second construction works for every odd m≥97: with t=6 floor((m−13)/42), the lower bound is I+(m−z)+min(o,z,3t). For all odd m≥121 one may alternatively take t=6 floor((m−13)/54) and use I+(m−z)+min(o,z,4t). In particular the exact regime eventually covers up to (4/9)m−O(1) doubled–empty pairs, with no congruence condition on odd m. The maximum of the available lower bounds applies. These results do not assert the upper bound when the number of pairs exceeds all available capacities.
* More generally, the packet sizes 3, 5, 7, and 9 have repair capacities 1, 2, 3, and 4; the same principle applies when usable closed groups of these sizes occur in another design.

## 1. The base packing and local replacements

An idempotent commutative quasigroup on the labels is a symmetric operation x*y in which x*x=x and each row x*· is a permutation. An odd cyclic group with x*y=(x+y)/2 is an example. For each internal pair {x,y} in each part, use the unique triple with third vertex the label x*y in the next part. These triples are transitive: x*y differs from x and y, so neither cross arc is flipped. They pack every internal pair and every nondiagonal interface pair exactly once, by the row-permutation property. The only leftover arcs are the m diagonal triples. Those at the m−z nonempty labels are transitive, including doubled labels; the other diagonal triples are cyclic. This first gives I+m−z.

Call a subset of labels D closed if the operation sends D×D into D. Its restriction remains a quasigroup, since the restricted rows are injective on a finite set. For any of the base triples, having two labels in D forces its third label in D. For an internal pair this is immediate; when one is a middle (center) label, solve the equation using the restricted row. Consequently the base decompositions of different disjoint closed groups can be replaced independently, without any change to a triplet outside those groups or conflict on any arc.

A repair packet of size L=2h+1 has h doubled labels, h empty labels, and one further label of any kind. Its natural baseline falls short of I_L+min(a_L+b_L,L) by exactly h, where I_L=3*choose(L,2). We give explicit arc-disjoint, orientation-independent repair packings achieving this many triples at L=3,5,7,9. List the h doubled labels first, then the one additional label, then the empty labels. Up to interchanging A,C and reversing every arc, there are just three forms: the two flip counts are (h,h), (h,h+1), or (h+1,h+1). The file packet_certificates.json gives one family of triples for each of these twelve patterns. Vertex numbers 0,…,L−1 are A, L,…,2L−1 are B, and 2L,…,3L−1 are C. The first f A–B diagonals and the first g B–C diagonals are flipped. The certificate sizes are:
    L=3: 11,12,12
    L=5: 34,35,35
    L=7: 69,70,70
    L=9: 116,117,117
For the (4,4) case at L=9, delete the unique triangle through the B_4 C_4 diagonal in the (4,5) packet, then restore the original direction of that arc. All remaining triples are unchanged. Each certificate can be checked by counting pairs in its triples and checking transitivity on the known interface directions. No listed triple lies entirely in one part; a triple with two vertices in a part has its two interface arcs both pointing into that part or both pointing out, so cannot depend on the missing internal orientation. If the additional single flip is on the other interface, simultaneous reversal and the A,C swap implements that pattern. As these are explicit witnesses, the use of an integer solver to discover some of them is not an assumption of the proof.

For example, for L=3 and both flips at label zero, a compact certificate is
    568 467 348 278 235 124 045 018 026 136 037
where 568 denotes the triple {5,6,8}. The two flipped arcs at B_0 are used in distinct tricolored triples. This illustrates why matching all the leftover diagonals does not alone obtain the theorem.

## 2. Getting many closed triples in every larger odd order

For any odd m≥9 there is an idempotent commutative quasigroup of order m with floor(m/3) pairwise disjoint closed triples. We use only the two standard existence results cited below, supplemented by small exact certificates. A pairwise balanced design partitions all label-pairs over odd-size blocks. Filling each block with its own commutative idempotent quasigroup yields one on the whole set: for a fixed label x, the other labels are partitioned by the blocks containing x, and the restricted row in each block permutes those labels, with x fixed. Every filled block is a closed subset, and a closed group in a fill remains closed globally.

* If 3 divides odd m, cosets of the subgroup of size three in Z_m are closed under the midpoint operation.
* If m≡1 mod 6 and m≥19, use an almost parallel class in a Hanani triple system (Vanstone et al., 1993). At m=13 the translates of {0,1,4} and {0,2,7} modulo 13 give a Steiner triple system. Its disjoint blocks {0,1,4}, {5,7,12}, {2,8,10}, {3,9,11} give the capacity four. The standard m=7 design has one closed triple.
* At m=11 use a five-point block and six other points. Take a one-factorization coloring of K_6, and turn each factor edge into a triple through its color's distinct center in the five-point block. The leftover K_5 is one block. In the midpoint factorization with six vertices infinity,0,…,4, the three edges {0,1}, {2,3}, {4,infinity} have distinct colors, so lift to three disjoint closed triples.
* At m=17,23 the exact data in packet_certificates.json builds a PBD using one five-point block with, respectively, 42 or 81 triple blocks. The nominated closed triples form disjoint sets of sizes five and seven. The verification reads both complete pair covers.
* For m≡5 mod 6 and m≥29 take a 3-group-divisible design of type 3^t 11^1 with t=(m−11)/3 even and at least six. Apply Colbourn–Hoffman–Rees: the group-size balance 11≤3(t−1), the cross-degree parity conditions, and divisibility of the intergroup pair count by three all hold. Fill each 3-group and fill the 11-group with the previous 11-point example. This gives t+3=floor(m/3) disjoint closed triples.

Pick min(o,z,floor(m/3)) disjoint pairs of physical labels, one from each category. Assign each such pair and one still unused filler label to a different closed triple, relabeling the whole design freely. There are always enough fillers because these packets use three labels apiece. Repair the packets independently to gain one triple each. The same argument with the m=3,7 quasigroup constructions gives their stated capacities.

## 3. Seven- and nine-label packets at all large odd orders

For L=7 or L=9 take t=6 floor((m−13)/(6L)) and u=m−Lt. Assume m≥12L+13. Then t≥12, u is odd and 13≤u≤6L+11. Colbourn–Hoffman–Rees gives a 3-group-divisible design of type L^t u^1: u≤L(t−1), L(t−1)+u and Lt are even, and L²*choose(t,2)+Ltu is divisible by three because t is divisible by six. Fill each group with an idempotent commutative quasigroup; fill the u-group specifically by Section 2, which gives at least four disjoint closed triples. Hence there are t closed L-groups and small disjoint closed triples outside them.

Write h=(L−1)/2. Given x=min(o,z,ht), write x=hq+r with 0≤r<h. Assign h pairs and one filler each to q of the closed L-groups, and one pair plus filler each to r of the small closed triples outside these groups. We have q≤t and Lq+3r≤Lt+u=m, so this assignment always fits. The gains are hq+r=x and each of the used packets is independent. The exact regime and claimed bound follow by comparing with the elementary upper bound.

## Attribution and verification

This supplements the single-interface exact optimum in Paper.md, and is not an official proof of [N87](https://lefttosolve.com/p/opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament). The general Kabiya–Yuster conjecture is in [Packing transitive triples in a tournament](https://math.haifa.ac.il/raphy/papers/tt3.pdf), Conjecture 1.1. The design existence theorems used here are [Vanstone et al., Hanani triple systems](https://doi.org/10.1007/BF02784058), and [Colbourn, Hoffman and Rees, A new class of group divisible designs with block size three](https://doi.org/10.1016/0097-3165(92)90099-G). No source attribution is claimed for algorithmically found finite triangle lists.

The companion scripts independently validate the literals and the Python script builds global packings on sample quasigroups, checking every used pair. No Lean or official checker was run.
