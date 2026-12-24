# A necessary quadratic area deficit for nonparallel-edge lattice polygons

Original queue #83, A256060, stage companion to the earlier Dec 13 exact table and parity-adjusted upper asymptotic. This is the Euclidean **edge radius** R convention, equivalently squared edge threshold n=R², matching the archived finite examples. It is not a claim that this is the literal wording of the current OEIS title, or a new solution to a current registered task. No priority, official check, or submission claim.

## Main result

Let M(R) be the maximum **doubled** area of a simple lattice polygon with all edges nonzero, pairwise nonparallel (also excluding antiparallel), and Euclidean norm at most R. Take one primitive vector u per unoriented lattice line through the origin with norm at most R, in angular order across one half-turn. Write v_u = floor(R/||u||)u. Let

    U(R) = (1/2) sum_(u<v) |det(v_u,v_v)|,
    C_R(w) = (1/2) sum_u |det(w,v_u)|,
    T(R) = U(R) - eps C_R((1,1)),

where eps is the common coordinate parity of sum_u v_u. The archived ASYMPTOTIC-AUDITED.md established T−M=O(R²), distinct from the leading R⁶ main term; this work proves there is a **mandatory loss** of the same order:

    liminf_(R→∞) (T(R)−M(R))/R²
      ≥ π/(8 ζ(2)) [3/8 + η/2 + (2 ζ(2)−3/2)²/(6+4η)]
      = 0.22767329... ,
    η = 1/(1+2ζ(2)).

This is a lower bound for the liminf, not an exact asymptotic coefficient. In particular a remainder o(R²) below T is impossible. At R=√n this says the unavoidable doubled-area deficit is linear-order in n.

The proof adds three useful structures: a local exact energy at each primitive ray; a global sum rule for its integer fan indices; and a lower bound for the number of index-one rays using a short-vector count, with no equidistribution of neighboring fractions needed. The finite window relaxation gives an independent practical way to strengthen the area bound without enumerating globally signed polygons.

## 1. Shape, sign, and an energy identity

Any permissible edge multiset can be sorted into a maximal signed-area convex polygon. For completeness, maximize signed double area over all permutations of that closed directed multiset; cycling a permutation preserves its area. For any given directed edge e at the beginning, swapping e with a following block of total w changes the area by −2 det(e,w). Consequently every prefix vertex is on its left side or on its line. Every edge is therefore supporting. Adjacent vectors are nonparallel, so each prefix vertex is a strict convex corner. The oriented edges follow the hull in its positive sense without a repeated lap. This reasoning applies even if intermediate permutations are not simple.

For a fixed selected support use nonnegative ray multiples b_i, with a sign sigma_i chosen for closure. Positive directed edges followed by negative directed edges, each group in primitive ray order, give the convex angular order. The mixed group contribution to the cross-pair area sum is zero because group sums are opposites. Within-group pairs have indicator (1+sigma_i sigma_j)/2. Set F=sum_(i<j) det(b_i,b_j) and D=sum_(i<j) sigma_i sigma_j det(b_i,b_j). Then the doubled area is (F+D)/2. Set G=−D, so that this support's deficit from its symmetrized cap F/2 is G/2.

For the full fan, append the closing ray (−1,0) as an auxiliary axis (not an additional edge). Index the first horizontal edge by 0 and the positive-height rays by i=1,...,j. Write u_i=(x_i,q_i); q_0=q_(j+1)=0 and otherwise q_i>0. Let b_i=m_i u_i, and Y_i the signed vertical prefix after b_i. Then Y_0=Y_j=0, and |Y_i−Y_(i−1)|=m_i q_i. Let X,Y be signed prefix coordinates and d be the corresponding signed pair sum. Processing an edge of slope parameter t=x_i/q_i leaves X Y−d−tY² unchanged: d increases by the determinant of old prefix with the signed edge. When moving to the next lower t, the potential increases by (t_i−t_(i+1))Y_i². At both axis endpoints Y is zero, and at closure X=0 and d=D. Thus exactly

    G = sum_(i=1)^(j−1) (t_i−t_(i+1)) Y_i².

This gives the upper bound F/2 even for a reduced support, without a full-fan requirement. In the full fan the angular consecutive determinants are one and the gap is precisely 1/(q_i q_(i+1)).

## 2. Unimodular disk fan and charge

Begin with the four axes and insert u+v between a consecutive positively oriented unimodular pair u,v in a quadrant whenever ||u+v||≤R. The inserted ray is primitive and both new determinants are one. Every integral ray strictly in such a cone is a positive integer combination of u,v by the integer inverse basis. In the quadrant, its norm is at least ||u+v||. Thus the finite process enumerates the full disk fan and every adjacent determinant is one (the last cone boundaries include the opposite axis). For each ray its neighbors satisfy u_(i−1)+u_(i+1)=k_i u_i, with integer k_i=det(u_(i−1),u_(i+1)). For nonhorizontal rays k_i>0 on the full useful fan. Writing the two neighbor vectors in their components parallel and perpendicular to u_i gives perpendicular components ±1/||u_i||, and

    k_i² ||u_i||⁴ + 4 ≤ 4 R² ||u_i||².

In particular k_i≤2R/||u_i||. The four initial axial indices are zero. Each mediant insertion adds an index 1 and increments the two adjacent indices by one. If N is the number of primitive unoriented rays, central symmetry therefore gives **sum k_i = 3N−6** across one half-turn. The horizontal contribution is O(R) (in fact 2 floor(sqrt(R²−1)) for R≥√2), so omitting it leaves a 3N+O(R) total.

## 3. The local energy

Put E_i=Y_i²/(q_i q_(i+1)) at an internal gap, and E_0=E_j=0. At an interior ray write l=q_(i−1), b=q_i, r=q_(i+1), P=Y_(i−1), Q=Y_i. The weighted square identity is

    E_(i−1)+E_i
      = (Q−P)²/[b(l+r)] + (rP+lQ)²/[l b r(l+r)]
      = m_i²/k_i + (rP+lQ)²/[l b r(l+r)].

It follows from the expansion (l+r)(rP²+lQ²)=lr(Q−P)²+(rP+lQ)². The first and last rays have one adjoining zero-height axis; with P=0 or Q=0 respectively their equality is simply E_(i−1)+E_i=m_i²/k_i. Thus G/2≥(1/4)sum_(i=1)^j m_i²/k_i, independent of the signs.

The older parity result identifies the globally optimal support for sufficiently large R: every ray at its maximum, except reduce one diagonal by one primitive step if eps=1. A short reminder of the separation argument: each primitive-length reduction w loses C_R(w) from the linear term of U, and any simultaneous reductions refund at most half of that linear sum. Primitive angular weighted counts give C_R(w)=(ζ(3)/(3ζ(2))+o(1))R³||w|| uniformly in direction. For eps=0 every different support thus loses ≳R³. For eps=1 the diagonal loss has norm sqrt(2); reductions of total norm ≥3 lose at least (3/2−o(1)) times the common R³ coefficient, and those of total norm <3 refund O(1), so all others are separated from the diagonal by ≳R³. The diagonal alternatives have equal cost under reflection. The archived sign-balancing construction closes this support with G=O(R²), so an area-maximizing support must be the stated one. The construction's only purpose here is the O(R²) upper loss, not any part of the new lower bound. The adjusted diagonal and horizontal omission change the total multiplier sum by O(R), not the limit.

A direct radial lower bound is available already from k_i≤floor(2R/||u_i||): the coefficient for G/2 is at least π/(4 ζ(2)) times I, where

    I = integral_0^1 t floor(1/t)²/floor(2/t) dt
      = 2 sum_(j≥2) (floor(j/2)²/j)(1/j²−1/(j+1)²)
      = ζ(2)/8 + 7ζ(3)/16 − (log 2)/2.

The partition uses intervals (2/(j+1),2/j] up to endpoints. Grouping j even and odd gives the two partial fractions in FanDefect.lean. The primitive radial density used here is justified in §5. Because the radial integrand before multiplication by t is O(1/t), a cutoff at t=δ has a uniformly O(δ) normalized tail: the sum of reciprocal lengths of raw lattice vectors up to T is O(T) by dyadic counting. This coefficient 0.18379677... is weaker than the full-fan result below.

## 4. Many index-one rays without neighboring-ray equidistribution

Fix 0<e<1/3 and use the shell r0=(1−e)R<||u||≤R. Its k is 1 or 2 since k≤2R/||u||<3. Its multiplier m is 1. If k=2, denote the left neighbor by u−w, so the right neighbor is u+w. Then det(u,w)=1, hence w primitive, and both ||u±w||≤R.

Fix an oriented primitive w. The integer points u with det(u,w)=1, if any, lie on a line spaced by ||w||. Their perpendicular distance from the origin is 1/||w||. In either sign of the projection on w, the shell plus both disk constraints restrict that projection to an interval of length at most h−||w||, where

    h = sqrt(R²−||w||^(-2))−sqrt(r0²−||w||^(-2))
      ≤ eR+1/r0 = H.

If H<||w|| there are no such points. Otherwise each interval contains at most floor(H/||w||) points; the subtraction of one spacing before counting is what makes this exact. Across the full circle there are at most 2 sum_(w oriented primitive) floor(H/||w||) eligible (u,w) pairs. Opposite rays occur in pairs (u,w), (−u,−w). Across a half-turn the number of index-two shell rays is therefore at most the one-fold sum. That sum is **exactly the number of all nonzero lattice vectors** of norm ≤H: each such vector is a unique positive multiple of its oriented primitive direction. The bound is π e² R²+o(R²), with neither a distributional assumption nor a replacement of floor by an average.

Let c=π/(2ζ(2)). Counting primitive shell directions gives c(2e−e²)R²+o(R²). Therefore among the nonhorizontal rays, the number with m=k=1 has liminf density (normalized by c R²) at least 2e−(1+2ζ(2))e². With e=η=1/(1+2ζ(2)), this is η. The choice is <1/3.

## 5. Summation and the constant

The number of ordinary lattice vectors of length ≤R is πR²+O(R+1), by the unit-square comparison. Summing by primitive multiple using Möbius inversion gives the primitive count πR²/ζ(2)+O(R log(2R)) (the tail of the absolutely convergent 1/ζ(2) series is O(1/R)). On a half-turn this establishes N∼cR² and m=1 count ∼(3/4)cR². It also justifies radial limits on intervals and their Riemann sums in §3. Before axis omission and adjustment the sum of all ray multipliers counts one vector of every pair ±v and hence is ∼πR²/2. Consequently

    sum m_i/(cR²) → ζ(2),       sum k_i/(cR²) → 3.

For any alpha, m²/k = 2 alpha m−alpha² k+(m−alpha k)²/k. If alpha² is between 1/6 and 1/2, among positive integer k the m=1 residual is minimized at k=2: twice the cross-multiplied difference equals (k−2)(2 alpha² k−1), nonnegative for k=1, k=2 and k≥3. At k=1 its excess over the minimum is 1/2−alpha². All other residuals are nonnegative. Sum the lower bounds, using the shell guarantee for the excess and the m=1 count for the baseline. Dividing G/2 by R² gives the lower bound

    (c/4) [2 alpha ζ(2)−3 alpha² + (3/4)(1−2 alpha)²/2
                   + η(1/2−alpha²)].

The bracket is 3/8+η/2 + (2ζ(2)−3/2)alpha − (3/2+η)alpha². Its optimum is at alpha=(2ζ(2)−3/2)/(3+2η), within the prescribed range (about 0.51638). This yields the main stated coefficient. The rational enclosure 0.2276730902... < coefficient < 0.2276734946... is certified independently in replay.py via Machin arctangent bounds and integral tails for ζ(2). The deficit has the proven order, not an asserted limit.

## 6. Finite weighted windows

For a block of ray increments from l to r let the local energy count all internal gaps at full weight, and adjoining gaps at half weight. In any partition of the increments a shared adjoining gap is thereby counted exactly once. For fixed relative signs, internal heights have form x+o_i (fixed integer offsets o_i). The allowed entrance height x has predetermined parity, independent of all signs. Retain x=0 at the first block and impose x+o_r=0 at the last block. In other blocks the weighted local sum is A x²+2B x+C with A>0. On the parity lattice its minimum is attained at one of the two points bracketing −B/A, by completing the square. For each fixed sign pattern the minimization is exact rational arithmetic. Reversing all signs and x preserves parity and the energy, so one sign may be fixed when considering every pattern.

Take the minimum for each block without interblock consistency, then maximize their sum over partitions of max block length W. This lower bounds G and is monotone in W. At W at least the full fan length it is exactly the vertical-closure relaxation; no horizontal closure guarantee is hidden in this claim. A direct DP for vertical, or both horizontal and vertical, closure provides an independent comparison. All scores are exact via the common-denominator weighted G. For full closure, G is an integer with the parity of F, since the doubled area is an integer (F−G)/2. A bound strictly larger than G_witness−2 certifies the known optimum for that support by parity.

The independent replay:
- Direct enumeration and mediant fan generation agree for all 484 limits n=17..500, with 119,700 nonhorizontal ray checks, including the charge identity and shell pair bound.
- Exact finite tables preserve the 84 prior parity-corrected support witnesses n=17..100, recheck their closed shoelace and signed-gap identity, and compare every width-1/4/8 lower bound to raw vertical DP.
- Literal integer-parity scan on 190 windows (all signs and allowed entrance heights, without using the vertex formula) agrees with the rounded quadratic solver.
- The width-eight bound certifies the prior exact gap in 19 cases using integer parity; the vertical relaxation certifies it in 49 cases. The two-coordinate DP independently rederives the old gap for all 13 n=17..29, using no score pruning. For example at n=29, G≥17 already follows from width eight and exactly matches the witness; at n=100 the vertical bound 62 does **not** prove the true 66.
- This is a proof tool and a new asymptotic bound, not a claim that the prior finite optima are novel here.

## Reproduction and verification scope

Run bash verify.sh /path/to/Lean-4.33.1 . FanDefect.lean covers the fan-index arithmetic, potential telescoping algebra, weighted-pair lower inequality and summation, charge update, dual residual optimization, partial fractions, and exact minimization on the parity lattice. The geometric convergence, support selection and lattice count remain paper proofs; the recorded Lean checks do not establish an end-to-end library theorem on polygons. The prior83.txt table is copied unchanged from the earlier checked Finite83.txt (SHA-256 4fce54fb4f86d77ea3cdd42bc20228efefe4038ae20169875c544dec14926e4f); its algorithmic premises and witnesses are cited, not a new independently fabricated baseline. No live official status or proof submission was attempted.
