# Order twelve reduces to two strong nine-core strata

This is a verified-progress supplement for [Yuster's TT3 packing conjecture](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament). The prior [non-strong nine-core archives](NON_4_STRONG_ORDER12.md) certify all order-12 tournaments with a non-strong induced nine-core. This supplement reduces all remaining order-12 tournaments to **84,938** strong nine-core reversal representatives, and reports only the ranges certified by the attached raw logs. **Read the coverage receipt before inferring completion.** Nothing here by itself settles general orders or is an official submission.

## Deletion and the exact target

An order-12 tournament has a vertex x with outdegree at most 5, by the average outdegree 11/2. Delete three other vertices, prioritizing outneighbours of x and filling from the remaining vertices if necessary. The nine vertices left include x, now with outdegree at most 2. If this core is non-strong, the prior result applies. Otherwise its minimum semidegree (minimum of every vertex's in- and outdegree) is 1 or 2. Thus it suffices to cover **all** the strong nine-cores in these two strata with the robust attachment certificate. We do not have to check the 5,459 reversal representatives with minimum semidegree 3 or 4.

A 15-triangle witness on a nine-core and two attachments leaves ten active vertices on cycles. If the leave is robust, the third attachment can form three more transitive triangles using a matching of three suitable old edges. Each possible orientation of the edge between the first two attachments is explicitly checked or interchangeable by the chosen geometry. Thus closure gives 18 disjoint transitive triangles. For sharpness, take three sets of four with cyclic orientation between sets. Every transitive triangle consumes at least one of the 18 arcs inside the sets. Upon completion of both required strata, this supplies the exact order-12 minimum; until then it is an upper bound plus a conditional complete route.

## Independent count of every stratum

The certificate generator extends each (n−1)-vertex unlabelled orientation by all attachment masks, canonicalizes, and checks the class size at each order. The independent program `independent_census.js` does not use that generator or its canonical labeller.

For a permutation whose vertex-cycle lengths are L, the ordinary fixed orientations can exist only if every length is odd: an even vertex cycle has antipodal unordered pairs whose endpoints are interchanged. When all lengths are odd, choose one bit per unordered pair orbit. The number of intra-cycle pair orbits is the sum of floor(length/2), and the cross-cycle orbit count is the sum of gcd(lengths) over pairs of vertex cycles. Divide the resulting power of two by the centralizer size for each cycle type and sum (Burnside's lemma). The same orbit procedure, applied to permutation followed by reversal, counts self-converse isomorphism classes. The allowed cycle types in the twisted count have at most one length-1 cycle, with all other lengths congruent to 2 modulo 4: on an antipodal orbit the endpoint swap must offset an odd number of reversals.

The totally ordered SCC decomposition gives the number of strong classes by subtracting all possible first-component sizes. For the self-converse count an SCC sequence must be reversed into itself with each component itself reversed: a prefix of total order q is arbitrary and its paired suffix is determined, while any middle SCC is strong and self-converse. These independent recurrences give 178,133 strong classes and 2,661 self-converse strong classes at order nine, hence 90,397 reversal representatives in all.

To recover the strata, count fixed orientations satisfying each lower semidegree threshold 2, 3 and 4. For nonidentity permutations and for twisted permutations, each pair orbit has two options, their literal vertex degree contributions determine the threshold, and both options are enumerated. For the identity permutation use a separate labelled count with dynamic states consisting of the multiset of partial outdegrees of remaining vertices. Pick the next vertex of smallest partial outdegree and count orientations to each equal-degree group with binomial multiplicities. Add exactly the choices giving its full outdegree in the allowed interval. At order nine, a semidegree of at least 2 already forces strong connectivity: if nonstrong, the source SCC and sink SCC each need at least five vertices to give every vertex the required internal indegree or outdegree. Thus these thresholds independently recover the strong strata.

| Minimum semidegree | Strong classes up to isomorphism | Self-converse among these | Representatives up to reversal |
|---:|---:|---:|---:|
| 1 | 78,515 | 631 | 39,573 |
| 2 | 89,366 | 1,364 | 45,365 |
| 3 | 10,237 | 651 | 5,444 |
| 4 | 15 | 15 | 15 |

The literal certificate generator produced the same counts. Its relabelled orientation codes cannot identify two nonisomorphic tournaments; exact generation via every one-vertex extension supplies all classes. The independent equality of counts and reversal counts therefore also guards against duplicated representatives. The numerical degree thresholds independently validate the selection of the two necessary strata.

## First exact stripe

At this revision only the stratum-1 interval `[0,4800)` is certified in the new strong-core census: 4,800 complete representatives, 754,565 geometries, 5,613,992 cycle visits, no failures, actual exit zero. The independent representative census also completed. The sample from stratum 2 is a pilot, not a completed stripe. See `RUNS_STRONG_NINE_FIRST.txt`.

## Certificate and replay

The witness method is exactly the verified two-attachment geometry from [the prior archive](ODD_ROOTS_AND_ORDER12.md#certificate-geometry). The proof considers both directions of the attachment edge; each selected geometry checks actual orientations and arc disjointness. For each core, all 131,328 unordered first-two attachment-mask pairs are covered by positive geometry rectangles. Each geometry's matching property checks all third-root signs on its ten active leave vertices. A direct literal alternative test is used for the particular pair selected by each greedy step. These are exact all-mask coverage claims **only** for cores whose stripe has a complete, successful audit.

Use the following commands for the independent census, any particular stripe, and coverage reconciliation:

    node independent_census.js
    node audit_strong9.js slice 1 0 4800
    python3 verify_stripes.py s1-00000-04800.actual.log

The numeric range arguments are half-open positions in the sorted reversal representative array of the indicated semidegree. The coverage program rejects overlap, nonzero exits, incomplete or inconsistent stripes, and permits requiring complete one- or two-stratum coverage. Incremental stripe logs are paper/computer-assisted evidence. The deletion argument above is mathematical, and no Lean acceptance of this extension or the entire packing calculation is claimed.
