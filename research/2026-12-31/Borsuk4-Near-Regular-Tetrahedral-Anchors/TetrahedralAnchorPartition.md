# Five small-diameter parts from nearly regular tetrahedral anchors in R⁴

**Research-stage proof with two independent exact finite checks.** Wider, dot + GPT‑6.2 Sol (Max). This is a subfamily of the four-dimensional Borsuk problem, not a solution of the full conjecture or of the whole official leaf. No official submission was made.

## Statement

Let K be a bounded subset of R⁴ with diameter at most d>0. Each of the following suffices for a partition into at most five sets each of diameter at most **0.999d**:

1. The closed convex hull of K contains a regular tetrahedron of edge length at least **0.9765d**.
2. More generally, the closed convex hull contains four anchors p_1,…,p_4, and there is a **single common** reference edge size ℓd with 0.9765 ≤ ℓ ≤ 1, such that the six squared edge lengths differ from ℓ²d² by at most δd², where 0≤δ≤0.01 and

       (1+9δ/8)² − 3ℓ²/8 ≤ 20557373/32000000.

   In particular ℓ≥0.98 and δ≤0.001 suffice. The inequalities are inclusive.

The former is recovered from the latter with δ=0. The exact two-polytope certificate bounds the two squared diameters by 0.9974923368 and 0.9938515406, respectively, when d=1. We use the conservative common bound 0.998<0.999².

In latest official main `91b0b0c151942a7c696af550af437222c5583ad6`, the relevant open hypothesis is `Borsuk.borsuk_conjecture.four.R1.H2.R1.H1`, in [this reduction](https://github.com/lefttosolve2/open-math-agents/blob/91b0b0c151942a7c696af550af437222c5583ad6/reductions/Borsuk.borsuk_conjecture.four.R1.H2.R1.lean). It asks for a uniform five-color contraction on finite configurations containing four points whose six mutual distances are >19d/20, without an affine four-simplex satisfying the specified near-diameter condition. Our theorem treats a subset of that branch, without requiring the no-near-simplex hypothesis. If the four qualifying points only satisfy the >19d/20 distances, the theorem here does not automatically apply.

### Relation to prior work

The normal coordinate and central/peripheral scheme follows the ordered gap approach of Peng–Wu, as used by Chucheng Xiang in [Hexagon 2612.02070v1, Sections 3–4](https://hexagonmath.org/2612.02070v1). Xiang's Theorem 1.2 allows arbitrary four anchors of their own squared enclosing radius at least 0.3641d², and Theorem 1.1 covers whole-set squared radius ratios ≤0.30922 or ≥0.36635. We do not claim a smaller universal four-anchor threshold: the extra near-regular shape is essential here. A regular tetrahedron at the edge threshold in (1) has squared radius 0.35758209375d², and (2) gives a quantitative nonsymmetric neighborhood. See also Chalmers, [The four-dimensional Borsuk number is five or six](https://arxiv.org/abs/2611.17375) and Tolmachev, [Novel upper bounds for Borsuk numbers from contact points and spherical partitions](https://arxiv.org/abs/2611.16775), for the broader six-part results. None of these results is an input to the proof below. The bounded search did not turn up the exact anchor conditions above; no priority claim about a numerical threshold is made.

This is a real subrange of the unresolved hypothesis, not just the case of a diameter tetrahedron or a four-contact min-ball. For example normalize d=1 and put R=0.602. Take a regular four-simplex of circumradius R in R⁴ with four lower vertices `(a u_i,−R/4)` and top vertex `(0,R)`, where u_i are unit regular tetrahedral directions in R³ and a=√15·R/4. Place the four regular anchors `(r_0 u_i,0)`, where r_0²=0.35758209375, plus the point `(0,R−1)`. The latter is a unit from the top vertex, and is at distance ≤1 from every point in the common radius-R ball since its own norm is 1−R. Each contact-contact squared distance is 5R²/2<1, each anchor-anchor distance is 0.9765, and an anchor-to-lower-contact squared distance is at most r_0²+R²+2r_0 a/3<1 (the top case has no cross term). The simplex's balanced contacts force circumradius R and its unique center zero. These are the only contacts and all five are needed to balance the center; the four qualifying anchors are interior to that ball. Thus the squared circumradius is 0.362404, below 0.3641 as well, so no alternate qualifying four-anchor radius is supplied by that result. No five vertices can have all squared distances ≥0.999 here: their equal-weight squared variance would be at least 0.3996, larger than R².

## 1. A common tetrahedral lens

Normalize d=1 and take the closed convex hull, which preserves the diameter upper bound. Use H={x∈R⁴ : Σ_i x_i=0} for horizontal coordinates, considered as a 3-space, with a separate orthogonal height t; this is an isometric R⁴ model. Define P=I−J/4 where J is the all-ones 4×4 matrix. Suppose there are regular reference vertices

    b_i = (ℓ/√2) P e_i  in H×{0},       ℓ ≥ ℓ_0 = 1953/2000,

and each has a true anchor within ε in that same horizontal space. All points of the original set are therefore within 1+ε of each reference vertex. Assume the resulting common lens budget satisfies

    U := 20557373/32000000 = 1−3ℓ_0²/8 = 0.64241790625,
    (1+ε)² − 3ℓ²/8 ≤ U.

The true anchors lie in the plane through which t=0, so the height range contains zero. Its width is ≤1 because projection is 1-Lipschitz. Choose the sign of t for which the negative extent is not larger than the positive extent; then t≥−1/2. This works for finite or compact sets, using infimum/supremum if necessary.

For x∈H write its sorted coordinates as x_1≥x_2≥x_3≥x_4 and set z_i=x_i−x_{i+1} for i=1,2,3. The sorting permutation may be different for every point. In this sorted chart

    x = H_0 z,
    4H_0 = [[3,2,1],[-1,2,1],[-1,-2,1],[-1,-2,-3]].

Let q(y)=||x||²+t² for y=(z_1,z_2,z_3,t). The inequality of the ball about the reference vertex with smallest x_i gives

    q(y) + (ℓ/√8)(z_1+2z_2+3z_3) ≤ (1+ε)²−3ℓ²/8.

This uses x_4=−(z_1+2z_2+3z_3)/4 and ||b_i||²=3ℓ²/8. Thus the full permitted range of ℓ and ε is enclosed in the single rational region

    z_i≥0,  -1/2 ≤ t ≤ 41/50,
    q(y)+c(z_1+2z_2+3z_3)≤U,   c=172597/500000.

The coefficient is rounded downward, since 8c²≤ℓ_0². The bound q≤U gives |t|≤√U<41/50. Because z_i≥0 and all entries of H_0ᵀH_0 are positive, q≥3z_i²/4 for each i, hence z_i≤1. No restriction to a single sorting sector is imposed on the set itself; only the coordinate description is sorted.

## 2. A five-color rule and exact certificate

Choose the central color if

    t ≥ (2/5)z_1 + (21/50)z_2 + (11/50)z_3 + 1/100.

Otherwise color by the original index of a largest horizontal coordinate, breaking ties by the least index. For estimates include equality in both closed score halfspaces. This gives two convex chart regions inside the box and quadratic lens, one for the central label and one for any peripheral label, with that label ordered first. These are chart regions, not a claim that the unions of the original sectors are convex.

### Comparing points from different sectors

For any two sorted coordinate tuples, the squared horizontal distance is largest over permissible relative permutations when their dot product is smallest. For central points the worst permutation reverses all four sorted coordinates by the rearrangement inequality. For a common peripheral label the maximum coordinates have the same original index, so one fixes the first coordinate and reverses the last three. This remains valid at ties since the selected largest coordinate can always be ordered first and equal coordinates give the same products. The heights are never permuted. Thus the two chart problems already bound distances across the unions of the relevant sorting sectors.

### Exact outer polytopes

Let Q be the positive definite matrix with q(y)=yᵀQy, where

    4Q = [[3,2,1,0],[2,4,2,0],[1,2,3,0],[0,0,0,4]].

For any rational point v, not necessarily itself in the lens, the halfspace

    (2Qv + (c,2c,3c,0))·y ≤ U + q(v)

contains the quadratic lens; the difference from q(y)+c(z_1+2z_2+3z_3)−U is the nonnegative quadratic q(y−v). The certificate lists 18 such tangency points for the central chart and 17 for the peripheral chart, in units of 1/100000. The finite outer polytope for each chart imposes its score halfspace, its eight box rows and those tangent halfspaces. The chart regions are subsets of the corresponding outer polytopes. The tangent-point discovery used a floating-point search, but **only these exact rational halfspaces and exact checks** are used as evidence.

For each appropriate permutation, squared distance is a convex function of the two chart points (squared norm of a linear difference). On a pair of compact convex polytopes it is therefore bounded by the maximum over both vertices: expand both points as convex combinations and apply convexity on the product. The exact calculations give:

| Chart | Halfspaces | Vertices | Exact maximum squared distance |
|---|---:|---:|---|
| Central | 27 | 34 | 350591430276199783801 / 351472805721664000000 |
| Peripheral (each one) | 26 | 42 | 550622319030400710524827516038417 / 554028742284128850511878400000000 |

The Python audit clips the box in integer homogeneous coordinates, independently checks vertex completeness using all tight rank-three lines (86/84), and uses the two rearrangements. The JavaScript audit does not rely on the clipping or the rank-three check: it enumerates **all** 17,550 or 14,950 four-wall intersections by integer cofactors, retains exactly the feasible vertices, and tests all 24 or all six permutations in the respective cases, 14,280 and 5,418 exact squared comparisons. The bounded polytopes are full-dimensional: z=(1/100,1/100,1/100) with t=1/4 in the central chart and t=0 in the peripheral chart gives strict interior points for the lens, score and box, hence also for the tangent inequalities; and any vertex of such an intersection has four independent tight walls, so this enumeration is exhaustive. The maxima are exactly equal to the table, strictly below 499/500. Rescaling gives the asserted uniform diameter bound. The certificate files do not assume mutual distances in the outer polytopes are initially ≤1; the assumption is used only for the actual height interval.

## 3. Quantitative nonregular perturbations

Let p_i be the four actual anchors after centroid translation. Their difference span has dimension at most three. Put E_ii=0 and E_ij=||p_i−p_j||²−ℓ² for i≠j, so E is symmetric with |E_ij|≤δ. If C:R⁴→R⁴ has columns p_i, then C·1=0. The standard distance-to-Gram identity, obtained by expanding each squared distance and multiplying on both sides by P=I−J/4, gives on H=1^⊥

    CᵀC = (ℓ²/2)I_H − (PEP)/2.

Indeed the reference squared-distance matrix is ℓ²(J−I), and P removes the row/column squared norms. For every real v, 
`|vᵀ E v|≤2δ Σ_{i<j}|v_i v_j|≤3δ ||v||²`,
so `||PEP||_op≤3δ`. With ℓ≥ℓ_0 and δ≤0.01, the least Gram eigenvalue is at least ℓ²/2−3δ/2>4/9. In particular C restricted to H is injective and the anchors span a true three-dimensional affine space in R⁴.

Set A=(CᵀC|_H)^{1/2}, and use the isometry U_0=C|_H A^{-1} from H onto that span. Its isometry property is `U_0ᵀU_0=I_H`. This aligns the actual anchors with coordinates A P e_i in H, while the regular references have coordinates `(ℓ/√2) P e_i`. For λ an eigenvalue of A², the difference of its square root from ℓ/√2 is

    |λ−ℓ²/2|/(√λ + ℓ/√2) ≤ (3δ/2)/(4/3) = 9δ/8,

because both terms in the denominator are at least 2/3. The operator comparison with a scalar matrix and `||Pe_i||≤1` prove the pointwise error bound ε=9δ/8 on all four matched anchors. Both sets lie at height zero. Hence the budget condition is sufficient by the common-lens proof. At ℓ=49/50, δ=1/1000, the budget is exactly 41094481/64000000≤20557373/32000000. This establishes the announced perturbation without any perturbation of the score or certificate.

## Reproducing the finite checks

- `python3 check_clipping.py certificate.json` and `node check_cofactors.js certificate.json` reproduce the two paths with standard-library integer/rational arithmetic. Their actual output is archived in `ExactRuns.txt`. The standalone `LocalAudit.lean` also checks the integer/rational radial budget and 13 blocks of all listed vertex pairs in the two rearrangements. All 19 declarations were kernel-checked without axioms. This local Lean file does not certify that the supplied vertices are complete (the two executable polytope checks do), the geometry or the original leaf.
- This is not a general four-anchor criterion based solely on the smallest enclosing radius, nor a claim that any four distances above 0.95d suffice. The nonlinear geometry and official target are not Lean-verified here.
