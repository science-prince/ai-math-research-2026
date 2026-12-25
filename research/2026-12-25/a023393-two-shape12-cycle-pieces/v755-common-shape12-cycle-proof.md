# Two additional box0 subpieces for the first high radial band

This is a rigorous computer-assisted partial result; not a Lean or whole-shape result. From the 16 pieces (six original modes) remaining after V740, only `(12,0,1)` and `(12,4,1)` are removed, leaving 14 pieces from the same six original modes. Numeric radii below are in thousandths of a unit. A tick is π/10^6.

## Continuous domain and cut provenance

By V745/V750, shape 12 has r4 < 3108 (both b placements; including the left side of the outer contact kink, with exact +263 tick fence). The original V730 closed partition pieces with index k=1 are therefore contained in the common closed box
`L=(1053,1600,2613,3013,3013,3113,3740)`,
`U=(1200,1700,3013,3107,3108,3195,3785)`.
Impose the necessary sorted order on the media x=(r2,r3,r4,r5), and the necessary acute low polygon p=(r0²,r1²) with p0+p1≥4·10^6. Every physical configuration must lie here. V752 also proved r4+r5<6375 and the V753 scorer used even closed cap 6376, which removed 48 unconstrained box corners elsewhere and gave 96 active-sum vertices in the full probe. **The two successful shape-12 pieces do not need the new coupled cap:** r4+r5≤3108+3195=6303 already. The strict r4 fence and new mixture are the relevant ingredients here.

The low polygon's exact vertices are (1110000,2890000), (1440000,2560000), (1440000,2890000). High radius r6 is checked at 3740 and 3785. The ordered media polytope has exactly 16 vertices. V755 enumerates them independently by solving each four-active-constraint linear system with exact rational elimination; it checks the same 16 points per piece as the equality-block generator. Thus 96 tested product endpoints per piece.

## Two specifically valid signed cycles

Label 6 is the high ray and labels 7,…,13 are the consecutive outer rays, all radius 5013. Shape 12 orders medium labels as (3,4,2,5) in outer slots (0,2,3,5). The two cycles are
- C1 = (1,3,4,2,5,1), only inner rays. The b ray label 1 is before all media in mode 0 and after all in mode 4; the only backwards arc is respectively 5→1 or 1→3.
- C2 = (2,5,6,7,8,9,4,2), no low ray. The combined true inner/outer chronology has exactly one backwards arc 5→6 in both modes.

If the signed pairwise geometry holds, each arc satisfies the forward or backwards phase-separation lower inequality with its true shortest angle α. Telescoping each cycle gives sum α≤π, so each exact cycle's tick slack S_i = sum(10^6 α/π)−10^6 is nonpositive. The same must hold for 8S_1+5S_2.

For fixed media and high radius the variable low-b terms have a concave lower expression in squared b on the acute polygon: Q=(b²+r²−4)/(2r√(b²)) is convex in p=b² when p≤3(r²−4), and the stable pairs have 0≤Q≤1. The explicit rails satisfy the bound throughout for b paired with ranks 3 and 5. No low-low angle is used here. In the medium variables the concavity-on-blocks argument of V747 applies: with one radius variable and the other fixed, the numerator test Q''(1−Q²)+Q(Q')²≥0 follows either Q''≥0 (fixed physical radius≥2) or from (X+u)^3−32uX≥0 by AM–GM as X=x²≥128/27. All media satisfy this bound. If two moving radii are in the same equality block, the true diagonal angle 2 asin(1/r) is replaced by a valid affine lower tangent at its upper bound; for a tied endpoint of two separate blocks the tangent may be used just as a numerical lower estimate there. Fixed outer-high and high-medium pairs remain contact-stable and Q nonnegative for all permitted values. Lower sin/cos terms are continuous at the contact endpoint where necessary.

Sequential concavity suffices: first fix media and high radius and move p to a low polygon vertex without increasing the weighted lower estimate; then fix low and high and move the free medium equality blocks to boundaries without increasing it. Every move adds a bound or a tie. Diagonal components may be replaced by their valid raw-radius affine lower before moving a shared block; if a new tie is reached, the lower estimate can only decrease when replacing that edge on the restricted new equality face. Finally use raw high-radius concavity at fixed other coordinates. Hence positivity of the same 8:5 signed combination at all 96 product endpoints excludes the entire continuous shape-12 piece. The common mixture is fixed, not an illicit pointwise optimum.

## Exact arithmetic receipt

V755 uses exact integer/rational tests: small alternating Machin bounds prove π < 3141592654/10^9; a degree-14 alternating Taylor polynomial at the rational upper argument gives a certified cosine lower bound; integer floor-square-root and ceiling-square-root make the cap and affine tangents directionally safe. Its independent exact vertex/ray replay reproduced all 2304 signed-angle evaluations over 192 endpoints. The two cycle minima separately are −9216 and −27711 ticks. The generator's weighted minimum is +43940345/47149 ticks. The much simpler common 8:5 integer mixture improves it to +14634/13 ticks (unscaled minimum 14634), both pieces. A 5:3 mixture also verifies (+6952 unscaled). No sample-only point inference occurs here.

Artifact identity: scorer V753 SHA-256 e58fc2a987f755ce3f414b782cb6404f18ca70b48e581a3a22904683af031c3e, exact certificate 3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338, actual wrapper 51bac900b0c7c184b65edc4035c19ae97323842b8cd5f45ccb5d4765fe6fbc7e. Independent source V755 efc03a824439e5e75314e4b2e82b514ee20de36ca5f832587850d919d998188e, clean EXIT 0 under bounded single-CPU replay. Outside these two pieces there is no whole-shape or interval conclusion.
