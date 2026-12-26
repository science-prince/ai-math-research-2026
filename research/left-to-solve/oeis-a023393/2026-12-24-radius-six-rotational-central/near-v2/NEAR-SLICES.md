# A023393 / radius 6: two complete near-saturation strata (same stage as v1)

Take a 28-point configuration at distance at least 2 between centers in the disk of radius 5. Assume exactly 15 radii are ≥4.2 and let r_max, r_min be the largest and smallest of the other 13 original radii. This supplement proves the conditional conclusion

    r_max ≥ 3.52  ⇒  0.85 ≤ r_min < 1.35.

Both endpoints use closed feasibility constraints, not a numerical optimizer. This is neither the unrestricted 28-point exclusion nor the official seven-bound R1.H2. The geometric implications and finite search coverage have paper proofs; the Int angular closure component is kernel-checked in v1.

## Fine radial cap and marker rows

Saturate the 15 outer radii by the archived lemma, leaving every inner point unchanged. Work in the 2,000,000 integer angular turn units defined in v1. The conservative outer lower gap is d=128188 and Δ=77180, with witness h at radius r_max. Let θ_Q(p,q) be the exact lower tick from fineAngle at radii p/1000,q/1000. The following cells have certified lower ticks:

    (3523,5000):102717    (3170,5000):64624
    (3520,5000):102508    (3026,5000):26311
    (3064,5000):40843     (3170,3170):204314
    (3170,3523):190330

The weight argument in v1 gives r_max<3.523 because 2·102717-d>Δ. Also E=Δ+d-2·102508=352 and 2·64624-d>E, so every other radius is <3.170. For t=3.026 and 3.064, each selected marker besides h has angle to an outer point at least the respective 26311 or 40843. The marker-marker minimum is at least 204314 (θ decreasing in both coordinates on [3.026,3.170]²); the marker-h minimum is at least 190330 (take the 3.523 upper endpoint and the smaller endpoint bound at 3.170 or t). Numbers θ_Q(t·1000,3523)=191748 or 191467 confirm which endpoint gives the minimum.

The v1 slot argument applies at these constants. For t=3.026, 204314+2·26311>2d+E, and 190330+102508+26311>d+Δ. Hence an independent slot set on path slots 1 through 14 has at most 7 other markers; at most 8 of the 13 inner radii including h reach 3.026. For t=3.064 both these inequalities remain strict and 190330+102508+40843>2d+Δ, so other markers cannot occupy slots 1 and 14: at most 7 interior radii including h reach 3.064. In sorted zero-based interior indices this gives r_4<3.026 and r_5<3.064.

Every queried fine angle is verified online in the finite replay using only rational arithmetic after guessing the integer t. For p,q>0 in the ordinary range the code checks the degree-22 alternating lower bound for cos(t·π_upper/10^6) against the rational cosine-law expression. The previous π interval is checked in v1; the script asserts the argument is below π_lower. The guess comes from floating acos but each accepted lower bound needs its integer certificate; decrementing only weakens an angle bound. Clipped cases use the exact constants 0 or 10^6. The independent supplement checks the displayed constants by evaluating the Taylor polynomial directly as a sum of rational terms.

## Radial search

Represent each original radius by min(99,floor(20r)). Ordered cell ranges are half-open [L,H), so real radius intervals are safely enclosed by closed [L/20,H/20]. The saturated cells are fixed to 99. The high h cell is exactly 70 (actual h ∈[3.520,3.523)); its fine interval and the new caps in the previous section further tighten the closed intervals when the angular matrix is computed. Use two first-cell domain checks:

    r_min <0.85:   c_0 in [0,17)
    r_min ≥1.35:   c_0 in [27,64)

The upper endpoint of the second interval is safe by the 3.170 cap on all radii except h. The program asserts that no tested branch remains. An integer budget or a leaf with a live coarse relaxation is not a proof and returns failure.

The cheap radial exclusions are:
* cell order and pair sum r_0+r_1≥2 (if a trial cell's upper radius is too small it cannot lead to a placement);
* 13-point minimum enclosing radius 1+sqrt(5), credited to Fodor's theorem as in the archived annulus proof. In particular, the first 13 centers cannot fit in radius 3.2. Additionally, if the sum of the largest two upper radius bounds for these 13 is at most 6.45, shift the center toward the largest by half the difference of the two upper bounds. The triangle inequality then puts the other twelve at distance at most half the sum, and the largest as well. If the largest actual radius is less than the shift, it is at distance at most the shift, which is also bounded by half the sum. This gives a disk radius ≤3.225, impossible;
* conservative outer-weight sum and individual weight-budget pruning. At fixed L, replacing a trial lower cell bound for one radius changes only its own monotone lower-bound weight. The archived table's relevant outer column monotonicity is audited in v1;
* reverse-pair and cycle bounds from earlier verified angular work. In any contiguous subset (discard extremes with span≥2 for the first bound), the reverse angle sum cannot exceed one turn. For span strictly below 2, the single-cycle constraint bounds the expanded positive edge sum E0+Σ M_t+(even?E_h:0) as in the archived PROFILES/EIGHT/CYCLIC papers. This replay tests all such available contiguous subsets. Restricting a pair within a cell can only increase its previous minimum; the endpoint-cell deletion tests use that pair's slack while holding the other pairs' lower bounds. The search never treats the actual r_i as snapped to a cell endpoint.
* optional gap Lagrange bound: given a cyclic sequence of inner markers, let q be the number of outer points in a marker-to-marker gap. Its length is at least B_ij, and for q≥1 additionally A_i+A_j+(q−1)d, because its gaps to the first and last outer points and all outer-to-outer gaps add. Subtract λq, with 0≤λ≤d. The minimum at q∈[1,m] lies at the break or an endpoint, since the two linear pieces have slopes −λ and d−λ. The code includes q=0 separately and uses the two best *distinct* neighbor edges at each marker, counted with weight 1/2. For a two-marker cycle the one neighbor is counted twice. If that lower sum plus λm exceeds one turn, reject. This only gives optional necessary conditions; in the replayed near-slices it contributes no rejections.

For a surviving box compute all pairwise lower angular ticks from the appropriate coarse/fine intervals. Exhaust all cyclic placements in the v1 difference-constraint relaxation. The outer points can be listed in a fixed cyclic order and h placed in the first gap by relabeling those outer points. Every other label has its possible insertion cuts considered recursively. For permutation symmetry the implementation requires **identical refined radial intervals, identical outer lower angle, and identical pair lower-angle rows to every third label**. Coarse intervals alone do not suffice after the rank-specific caps. When two abstract labels are interchangeable they may be ordered without loss. Optional arc consistency checks angle projection windows relative to the anchor and one outer point, and conservative containing outer-slot spans; the alternative replay does not use this step.

Every finite-width split is at an integer midpoint, covers all remaining cells, and excludes no genuine configuration without one of the necessary tests. The search includes no branch-and-bound assumption of a continuous optimizer. A complete, uncapped run with zero survivors proves only the indicated conditional slices.

## Verification

From the directory containing v1 T.txt (SHA af84c6ba…), run bash verify-v2.sh. Standard mode traverses highest-index maximum widths first and uses arc consistency. Plain mode traverses lowest-index maximum widths first and uses only incremental insertion. Standard near-upper h experiment: 5,203 radial nodes, 949 angular boxes, 323,827 order states. Alternate near-upper experiment: 3,399 radial nodes, 824 boxes, 2,516,501 order states. Near-low experiment with strict label equivalence: 26,755 radial nodes, 2,407 boxes, 1,297,363 order states. All three were complete with zero survivors/caps. Separate ongoing work explores the unsolved middle interval and smaller exterior counts.
