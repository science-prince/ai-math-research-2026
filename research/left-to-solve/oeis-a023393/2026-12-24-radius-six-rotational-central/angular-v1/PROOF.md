# A023393 / radius six: nonconsecutive angular bounds and outer-slot rigidity

This is an interim extension on queue item #17. The cached target R1.H2 asks for seven upper bounds; this package concerns only possible 28-point packings in a radius-five center disk (unit disks in a radius-six container). It does **not** exclude all such packings or provide a stock proof. The archived angular work already gives 27 ≤ a(6) ≤ 28, excludes 29, and in the 15-outer stratum excludes eight other centers reaching 3.15. We credit its exact angle table, saturation lemma, and the older radial-profile/cycle investigations. The refinements below are separate from the earlier symmetric configurations. No network or live status was checked.

## 1. Full angular feasibility of one radial box/order

For radii x,y, let θ(x,y) be the minimum separation angle for Euclidean distance at least 2, clipped to 0 when |x−y|≥2 and to π when x+y≤2 outside that case. Cases x+y<2 are impossible even if the angle is π; treating them as θ=π is safe for a necessary test. An origin can be assigned any direction; if truly feasible its partner's radius is at least 2 and this constraint has θ=0.

For every pair use a certified lower **integer** angular bound w_ij in units π/10^6, and C=2·10^6. We may take w_ij from the archived T lower table for ordered radii in radial intervals [L_i/20,H_i/20], using

    w_ij = min(T[L_i,H_j], T[min(H_i,H_j),H_j]), i<j.

The supporting monotonicity is the same as in the archived Monge work: increasing the larger radius weakens required angle, and with larger radius fixed the minimum across the allowed smaller interval is at an endpoint (convex cosine, with clipping extended to the endpoints). The bounds remain sound under ties and when H_i exceeds H_j. For the 15 saturated points the archived saturation lemma moves their radii exactly to 5; using the cell [99/20,100/20] yields an equal or weaker angle test. Set d=T[100,100]=128188, so any directed gap between successive saturated points is at least d tick units.

For any particular cyclic order P indexed after cutting at its first point, an angular realization in these integer lower bounds is equivalent to the difference constraints

    t_j − t_i ≥ w_{P_i,P_j} − C·[j<i].

The opposite direction imposes the upper bound C−w, so a feasible realization has every pair's smaller angle at least its lower bound. If real t satisfy these relaxed integer bounds, floor preserves them: if a−b≥integer k then floor(a)−floor(b)≥k. Thus integer ticks do not further weaken this relaxation. No step asserts that the fixed lower bounds recover the shape of the original disks.

A matrix D of all longest-path difference lower bounds is closed when D_ii=0 and D_ij+D_jk≤D_ik. For a new vertex X in a known insertion cut, let ℓ_i be the lower bound for t_X−t_i and r_i that for t_i−t_X. Put

    U_i = max_j(D_ij+ℓ_j),        V_i = max_j(r_j+D_ji).

Any feasible extension requires U_i+V_i≤0 for every i. This is sufficient too: assign t_X=0 and t_i=V_i. Closure gives V_j≥V_i+D_ij and V_i≥r_i. Also U_i≥ℓ_i and V_i≤−U_i. The new closure for old i,j is max(D_ij,U_i+V_j); the new row and column are V and U. Closure and equality of permissible assignments follow from one-step transitivity and V_i+U_i≤0. A failed check has a positive closed walk witness; every directed cycle of positive weight would sum genuine difference constraints to 0≥positive. In a full cyclic order that means a cycle's sum of pair-angle bounds exceeds C times its number of backwards jumps. This explains why using only one successor cycle can miss contradictions on many nonconsecutive pairs.

For a fixed candidate X, scan **all** insertion cuts g in O(n²) using intervals instead of solving a closure at each cut. For i<j put z=w_{P_i,X}+w_{P_j,X}. The cycle through the old path j→i conflicts exactly on cuts i<g≤j if D_ji+z>0, since D_ji≤0 and z≤C. The opposite cycle through i→j conflicts exactly outside that interval if D_ij+z>C, since D_ij≤C and z≤C. The self pair gives 2w−C≤0. Therefore intersection of mandatory intervals minus the union of forbidden intervals is precisely the insertion domain; a prefix sum computes the union. The Lean module proves the lifted algebra and both interval tests. Its finMax implementation uses a nonempty finite domain; it proves algebra at Int tick scale, not the entire real angle reduction or a global search theorem.

## 2. Outer-slot rigidity for a large interior outlier

Assume exactly 15 of 28 centers were of radius ≥4.2; after valid saturation move they are at 5. Let h be a largest remaining center, whose radius is less than 4.2. Its own outer gap is slot 0; the other gaps are slots 1 through 14, in circular order. Let a(r)=θ(r,5) in the same tick units (true angles real), and let a_h be a lower bound for h. Write each actual outer gap as d+δ_i, δ_i≥0, with sum Δ=C−15d=77180. Slot 0 has length at least 2a_h, because h is between the two adjacent outer centers. Thus all gap slack outside slot 0 has total ≤E=Δ+d−2a_h whenever E≥0. If E<0 the hypothesis is already impossible.

We also reproduce the radial weight implication, in conservative integer units. For each inner center let a_i^lo≤a(r_i) with 0≤a_i^lo≤d, and assign w_i=max(0,2a_i^lo−d). Give every outer point weight d and omit zero weights. For two positive-weight centers every directed gap between them is at least the average of their weights. Indeed if one is outer the bound is a_i^lo; for two inner centers use increasing the larger radius to 5, then min(a_i^lo,a_j^lo)≥(w_i+w_j)/2. Outer pairs use d. Thus Σ_inner w_i≤Δ. Choosing a_h fixes w_h=2a_h−d>0 in the rows below. Hence any other center with its own w_i>E is impossible. This makes the numerical upper cap on all other radii explicit.

For two chosen interior markers in the same outer slot, the enclosing angular arc (outer-to-outer) is at least a_i+a_j+θ_ij. The same lower bound holds for two in adjacent slots, across their enclosing pair of outer points, with the intermediate outer center on that arc ignored. Unless this arc uses slot 0, its length is at most 2d+E (and at most d+E for one slot). If a tested pair includes h, use d+Δ for the same slot or 2d+Δ for adjacent slots. The second directed arc similarly yields the complementary slot bound in the fixture code. All arguments are for real angular positions with lower integer constants and keep equality at radial thresholds.

Use three closed cells [3.40,3.45], [3.45,3.50], [3.50,3.55] for h. The r>3.523 part of the last is already disallowed by the old weight argument, but the broader cell is safe. With lower a_h from the left endpoint, all other inner radii are below the respective caps [3.25,3.25,3.20] by the weight argument above; θ(r,5) increases on [3,4.2]. If those other radii are at least t=3.10, they have outer angle ≥a_m=50544 and mutual angle ≥T[20Rcap,20Rcap]. The latter holds since on those narrow intervals θ decreases in both radii: the smaller radius squared exceeds the larger squared minus 4. To h their angle is bounded by the minimum lower table value at the two endpoints of their interval and the upper endpoint of h's cell. The resulting exact integer row data are:

    h cell      cap   t     a_h    a_m     B_mm    B_hm    E
    68–69       65    62    92971  50544   199113  192068  19426
    69–70       65    62    97244  50544   199113  190089  10880
    70–71       64    62   101082  50544   202332  188719   3204
    69–70       65    61    97244  36243   199113  190089  10880
    70–71       64    61   101082  36243   202332  188719   3204

Radial entries are in units 1/20. Each row has B_mm+2a_m>2d+E and B_hm+a_h+a_m>d+Δ. Hence the other markers cannot share or occupy adjacent nonzero slots, nor share slot 0 with h. For the first three rows one also has B_hm+a_h+a_m>2d+Δ, so slots 1 and 14 are forbidden for the other ≥3.10 markers. At most six lie in the twelve-slot path 2,…,13 (pair consecutive vertices), hence **at most seven inner centers, including h, reach 3.10 whenever h reaches 3.40**. The last two rows allow slots 1 and 14, so in the fourteen-slot path at most seven other ≥3.05 markers occur: **at most eight including h reach 3.05 whenever h reaches 3.45**.

In the latter case, if there are seven other ≥3.05 markers, write the occupied slots in increasing order s_0,…,s_6. Consecutive spacing at least 2 and endpoints 1≤s_0≤s_6≤14 imply s_i=2i+1+ε_i with ε_i∈{0,1} and ε_i nondecreasing. Thus the slot pattern belongs to exactly eight candidate layouts, not eight guaranteed packings. If six of these seven other markers reach 3.10, at most one end slot may be used, and at least one must be used (otherwise twelve interior slots hold at most six). The only end-slot-singleton layouts are the two alternating patterns.

## 3. Exact replay and present frontier

Running the independent Python checker uses exact rational cosine bounds (Machin π interval and alternating long cosine polynomial) for the 10,201 archived table entries. In the ordinary positive-angle interior this performs 5,560 polynomial comparisons. It then independently checks the five rows above and enumerates all 2^14 slot subsets. It compares an incremental closure with from-scratch Floyd closure and independently compares a subset of complete orders with literal monotone integer angle-vector enumeration.

The JS fixture solver rules out four widened boxes taken from radial pilot survivors/frontiers. They are not a covering proof. The basic mode exhausts every possible insertion order (with safe tie symmetry among identical radial cells), using the cut test and full closure. Outer labels are interchangeable, so h may be put in the first original outer gap without loss. Both modes reject, with respective node counts basic 377/1849/1537/13877 and optional interval-consistency 1/133/307/4156. The optional mode projects each candidate cut's angles relative to the first outer point and h, checks pair supports plus enclosing slack bounds, and iterates arc consistency. Soundness uses only necessary projected angle tests, so pruning not required for main fixture agreement. A capped or live search is **never** an exclusion proof. The original 28-point question, the m=15 covering search, and the official seven-bound statement all remain open here. Do not count each fixture, style of replay, or theorem within this stage as another solved question.
