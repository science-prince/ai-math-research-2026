# Row-profile and translated triple packing constraints on the Steiner regular branch

This note gives necessary restrictions on a hypothetical Steiner system S(6,9,45) admitting either regular group G=C45 or G=C5×C3². It assumes the previous independently verified short-block description, repeated below where used. The compatible profile integer vectors are not actual designs. Neither regular branch nor the whole official existence problem is settled.

## A. A translation-resistant group-divisible residual design

Let Q be the subgroup of order 5. Its nine cosets are called rows, each with five points. The ten blocks containing one fixed full row R partition the other forty points into ten four-sets, one per block outside R, because every six-set R plus a new point lies in a unique block. The previous classification of 5-fiber blocks shows that these ten groups form two cohorts: in each of two disjoint sets of four outside rows, its five groups each use one point in each of these four rows. The two cohorts partition the eight outside rows. Within a cohort the five groups are permuted regularly by Q.

Fix A⊂R with |A|=4. Its derived design is S(2,5,41): erase A from all blocks containing it. There are λ4=82 such blocks, ten of which also contain the missing point of R. Those ten blocks give the groups above. The 72 other blocks, restricted outside R, form a 5-group-divisible design of type 4^10 on the 40 outside points: a pair in one group cannot appear again, whereas a pair from different groups must appear in exactly one of these blocks. Thus each of the 72 outside 5-sets is transversal to the ten groups, and their C(5,2)·72 covered pairs are precisely all 720 eligible pairs.

In addition, the C(5,3)·72=720 triple incidences among these outside 5-sets are in **different Q-orbits**, not merely different as raw sets. Indeed suppose T contained in E and T+q contained in E' for two of the 5-sets and q∈Q. If q=0, having both triple incidences in different blocks would violate uniqueness for a cross-group pair. If q≠0 then A and A+q are distinct four-subsets of the same five-set, so they intersect in exactly three points. The distinct blocks (A+q)∪(E+q) and A∪E' share those three points plus T+q, impossible. This also handles E'=E with a nonzero shift. Every triple of outside points has a Q-orbit of size five, since a Q-invariant set must have cardinality divisible by five.

There are exactly 1536 eligible triple Q-orbits (three distinct groups), with capacities 16, 464, 1056 for row profiles 3, 21, 111. A proof independent of all phases: if all three points are from the same row, every choice works (8·C(5,3)=80). For a pair in one row and singleton in another, the singleton has three eligible choices if in the same cohort (only two forbidden group labels) and five otherwise, giving 8·C(5,2)·(3·3+4·5)=2320. For three distinct rows there are eight unordered same-cohort triples of rows with 5·4·3 choices each, and 48 mixed triples with 5·4·5 choices each, giving 5280. Divide each by 5. The included exact checker independently enumerates outside triples modulo Q in phase-zero coordinates; changing phase by a cyclic shift on each row preserves the entire Q action.

A 9-block has at most one four-or-more row except the special full-row blocks themselves, which have one full row and four singletons. In fact if it had two rows of size 4, their intersections with any nonzero Q-translate would already total 6. In a full orbit with exactly one four-row, precisely one representative has its four-row subset equal to A (unique row translation and then unique missing-point shift). Thus there are exactly 72 full orbits with maximum occupancy 4. The two full-row orbits of profile 51111 came from the paired five-fiber condition. In particular n432+n4311≤16: every such orbit's unique base outside 5-set uses a triple in one outside row, and no Q-orbit of these triples is repeated. This is stronger than the aggregate occupation-only bound 20 and is independent of which of the nine short skeletons or paired phase configurations applies.

## B. Exact occupation moment identity

For a block's profile p (positive row occupancies in decreasing order), define c(p,h) to be the number of its partial subsets whose positive row occupancies in decreasing order equal h. Thus to compute it, choose |h| distinct rows, assign the multiplicities in h over them in each different way, and multiply their binomial coefficients. Here |h| denotes the *length* (number of positive rows), while t is the *sum* of h. For example, c((2,2,2,1,1,1),211)=57.

Every block B shares at most five points with its four nonzero Q translates (they are distinct since 5 does not divide 9). Summing these intersections gives Σ_i p_i(p_i−1)≤20, or Σ_i binomial(p_i,2)≤10. There are just 18 integer partitions of 9 with parts at most 5 and this bound, exactly the candidate profiles in the code. This inequality also forces the four singletons when a full row occurs.

The five short blocks stabilized by P (the order-9 subgroup) have profile 1^9. Every ordinary short block (stabilizer of order 3) has profile 222111. To see this, the cyclic quotient G/H≅C15 has Q-coordinate mod 5 and row coordinate mod 3; the four possible base triples 014, {0,1,12}, 028, 029 verified previously each have one repeated row coordinate and three different Q-coordinates. Lifting gives three two-point rows and three one-point rows. There are k=30 such blocks in the cyclic case, k=120 in the elementary case; all other block orbits have length 45.

For each t≤6 and occupancy pattern h summing to t, double count (t-set S, B) with S⊂B and profile h. The number for the whole vertex set is λ_t c(5^9,h), since any t-set appears in λ_t=binom(45−t,6−t)/binom(9−t,6−t) blocks. Subtract the three known factors before dividing by 45:
    
    ∑_p c(p,h) n_p = (λ_t c(5^9,h) - 5 c(1^9,h) - k c(222111,h)) / 45.

Only the two shown short types are removed; the two full-row orbits remain in n. Combine the nine moments h=211,5,221,42,411,33,321,3111,222 with the integer coefficients below, interpreted at scale 2940:

| h | scaled coefficient | cyclic RHS | elementary RHS |
|---|---:|---:|---:|
| 211 | −40 | 114762 | 114648 |
| 5 | 42720 | 2 | 2 |
| 221 | 320 | 27990 | 27960 |
| 42 | 7476 | 80 | 80 |
| 411 | −1464 | 700 | 700 |
| 33 | −7830 | 80 | 80 |
| 321 | 15 | 5600 | 5600 |
| 3111 | 90 | 14000 | 14000 |
| 222 | −2520 | 1866 | 1864 |

The exact per-profile identity gives, after dividing by 420,

    7 n_321111 = 96 + 87 n_432 + 20 n_4311 + 32 n_411111 + 162 n_333
                   + 38 n_3321 + 27 n_3222 + 8 n_22221 + 2 n_21111111.

This is a certificate of an all-regimes scope bound n_321111≥14, i.e. at least 630 full blocks of profile 321111. It also forces at least six orbits with at least two rows of size 3, counted separately from profiles having a four-row: the (3,3) moment reads 4(n432+n4311)+3n333+n3321+n33111=80, and the new triple-shift cap makes the latter terms at least 16.

If n_321111=14 the identity forces n_21111111=1 and all other positive-cost profiles zero. Rational row elimination of the moment equations in the nine remaining variables gives rank nine. The unique occupation-count vector at this numerical minimum is verified exactly against *all* t≤6 moments: both groups require n_51111=2, n_4221=8, n_42111=64, n_33111=80, n_32211=393, n_3111111=273, n_2211111=640, n_111111111=40; n_222111 is 639 cyclic, 637 elementary. This establishes sharpness for the occupation-only relaxation, not for the design existence problem. No assertion is made that the required group-divisible design is realizable for any relative phases or that existing 9-block orbit instances were solved.

## Verification
Run bash replay.sh. No MILP, external solver, floating point, or search effectiveness claim is needed for the reported certificate. Python enumerates all exact moments and occupancies, performs rational row elimination, and replays the eligible-triple capacity. Lean kernel checks five finite claims including the dual coefficient row, two right-hand-side vectors and the shared constant. The passage from the Steiner axioms to the moments and group-divisible triple packing is written mathematics rather than a Lean theorem about the original official conjecture.
