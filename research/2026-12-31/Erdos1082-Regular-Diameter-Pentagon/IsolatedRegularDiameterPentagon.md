# An isolated regular diameter pentagon and eight distances

**Research-stage paper proof with two independent exact finite audits.** Wider, dot + GPT‑6.2 Sol (Max). This is not a proof of Erdős 1082(i) or of the unrestricted official leaf. No official submission was made.

## Statement and placement

Let A be a finite subset of the plane, with no three points collinear. Suppose A contains the five vertices P of a regular pentagon, its diameter equals the length of a diagonal of P, and the only diameter pairs in A are the five diagonals of P. If A determines at most eight distinct distances, then |A| ≤ 15.

More precisely, at most five points of A outside P can lie off all five reflection axes. The axis bound is separate: each reflection axis contains a vertex of P and hence at most one point of A\P. If the center is selected, it is one point on all five axes and excludes any further exterior point on any of those axes: that point, the center and the axis vertex would be three collinear points. The off-axis argument needs no general-position assumption.

At official main [625a73bd](https://github.com/lefttosolve2/open-math-agents/tree/625a73bdc9321d0cb020d461c286a928e364b6d9), the relevant residual leaf is [`Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`](https://github.com/lefttosolve2/open-math-agents/blob/625a73bdc9321d0cb020d461c286a928e364b6d9/reductions/Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H4.R1.lean). It assumes n=2D+2, D≥8, a diameter five-cycle and diameter multiplicity ≤5. When this five-cycle is regular and D=8, its five diagonal pairs use the entire diameter multiplicity; the result contradicts n=18. This note only proves the regular case. See also the [nine-distance extension](NineDistanceExtension.md) for the local D=9 result. The broader D=7 statement is not claimed as new: Alon Amit and Claude's [seven-distance classification](https://hexagonmath.org/2610.00534v3) gives the two sixteen-point triangular-lattice types. The upstream [regular six-distance proof](https://github.com/lefttosolve2/open-math-agents/blob/625a73bdc9321d0cb020d461c286a928e364b6d9/proofs/Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean) also uses the five axes and one orbit when only five shorter values are available. Here the gap structure controls up to seven shorter values, and the two-orbit case uses a separate exact argument.

**Additional prior-literature check.** Amit and Claude's December 30 preprint [The largest planar eight-distance set](https://hexagonmath.org/2612.12529v1), §7 Theorem 13, lists all five 18-point configurations with at most eight distances (computer-assisted and not human-refereed according to the preprint). Four are the side-two lattice hexagon H₂ with one point removed, and the fifth is its stated lattice region P. The lattice row b=0 has five points in H₂, hence at least four after any such deletion; the displayed P also has four points on b=0. Thus the broader 18-point no-three-collinear exclusion is already a consequence of that preprint, independently of a regular pentagon. The preprint also classifies the single 19-point configuration; it does not classify all 16- and 17-point configurations. We do not claim the 18-point exclusion as new, and our direct regular-pentagon bound |A|≤15 is not based on that classification.

## 1. Rank gaps in a five-distance word

Normalize the circumradius of P to 1 and its center to the origin, with vertices p_j of arguments 72j degrees. Put φ=(1+√5)/2, S=3−φ and L=2+φ; these are the squared side and diagonal lengths. Let D be the set of all squared distances strictly below L. By isolation all distances from outside points to P or to other outside points are in D, and S∈D with |D|≤7.

Every off-axis D5 orbit has exactly one representative z=(x,y) whose argument θ lies in the open interval (0°,36°). The distances to P, in increasing order, have vertex indices 0,1,−1,2,−2. Write d_0,…,d_4 for their squared values in that order, not in original vertex order. With U=d_1−d_0 and V=d_2−d_1, the four positive gaps are

    (U, V, φU, V/φ).

Indeed U=Sx−2 sin(72°)y and V=4 sin(72°)y. The third gap is φU since φS=2φ−1 and sin(144°)/sin(72°)=1/φ; the fourth is V/φ. Conversely the two gaps recover x=(U+V/2)/S, y=V/(4 sin(72°)), so an increasing five-distance word identifies at most one D5 orbit. If r²=x²+y², the five-word moments satisfy

    mean(d_i)=1+r²,   Σ_i (d_i−mean)^2=10r².

These follow by summing the unit radial coordinates and their products; the sums of cos² and sin² are both 5/2 and the sum of sin cos is zero.

### Two different words cannot share four levels inside the diameter lens

If distinct five-words share four values, their union has six levels and they omit two different indices i,j (0-based, increasing labels), one omission per word. The five adjacent union gaps are all positive. Enforcing the two gap identities for both words gives four homogeneous linear equations over K=Q(φ). In the 15 cases, the only positive gap rays occur for omissions (0,3) and (2,5). In the other 13 cases the exact row-space certificates in `LocalAudit.lean` supply a nonnegative, nonzero linear combination of the rows, a contradiction when dotted with a strictly positive gap vector. In the two surviving cases the respective rays, scaled to last gap 1, are

    (φ², φ, φ, φ², 1),    (2−φ, 1, φ−1, φ−1, 1).

For a fixed ray with normalized levels x_j (starting at x_0=0), actual union levels are b+t x_j, t>0. For each omission k let m_k and r_k be the mean of its five x-values and one tenth their squared deviation sum. Its mean and variance identities give b+t m_k=1+t² r_k. Subtracting gives t=(m_i−m_j)/(r_i−r_j). Substitution in (0,3) gives t=φ−2<0. In (2,5) it gives t=1 and the highest actual level L+1/5>L. These exact values are reproduced by the Python check. Sharing all five levels would give the same orbit, already excluded by recovery of x,y. Thus distinct off-axis orbits whose words consist of shorter-than-diameter values share at most three levels.

### A seven-label pool supports at most two such orbits

For a smaller pool, two distinct orbits already force at least seven levels since their two five-words share at most three. If three distinct orbits use a seven-label pool, the two omissions of each word are disjoint from the two omissions of each other word. This is just the inequality `|word_i ∩ word_j|≤3` on a seven-element set. There are 7 choices of the one label omitted by none and 15 partitions of the remaining six into three unordered pairs, exactly 105 systems. Each must satisfy six homogeneous gap equations in the six positive adjacent union gaps. Exact rank counts are 67 rank six and 38 rank five; none of the one-dimensional kernels has a strictly positive vector. A second argument checks a nonnegative nonzero row-space witness for each of the 105 cases in the standalone Lean audit.

For all these linear tests, the row construction is uniform. For indices j_0<…<j_4 of a retained word in the sorted pool, let I_k be the indicator row of elementary gaps between j_k and j_{k+1} (including the former, excluding the latter). The two rows are I_2−φ I_0 and φ I_3−I_1. The dual coefficients over Z[φ] in `LocalAudit.lean` are checked on this actual row construction, not on precomputed ranks. The independent JS audit verifies the triple rank using determinants/cofactors in Q(√5), rather than using the witnesses.

## 2. At most five selected points in any single orbit

Suppose an orbit contributes at least six points. The two chiralities are the rotations of z and the rotations of its conjugate, with five positions each in Z/5. At least one chirality contributes three points. Every triple among those five positions realizes both cyclic gaps 1 and 2, since neither the 5-cycle nor its complement has a triangle. Thus both same-chirality squared lengths r²S and r²L occur. Both chiralities occur; their rotation-index sets I,J have |I|+|J|>5. For every k, I meets J+k, so all five cross-chirality squared lengths occur as well.

For θ other than 18°, all five cross lengths are different: equality for different residues would imply 4θ≡72(i+j) mod 360°, forcing θ=18° in this open sector. No cross length equals r²S or r²L, since that would force 2θ to be a multiple of 72°. This would give seven distinct inner lengths, which alone do not yet contradict |D|≤7. The following strict geometric comparison supplies an eighth. Let e be the unit direction at angle 18°, and put t=r cos(θ−18°). The longest orbit chord has length 2t: among the cross angles ±2θ+72k the closest to 180° has angular deviation |2θ−36°|, and the longest same-chirality chord is 2r cos(18°)≤2t. The scalar projection of z−p_{−2} on e is t+cos(18°), since e·p_{−2}=−cos(18°). This projection is no greater than |z−p_{−2}|, which is strictly below 2cos(18°) by isolation. Hence t<cos(18°) and |z−p_{−2}|≥t+cos(18°)>2t. The squared distance from z to that original pentagon vertex is a strictly larger eighth shorter distance. The comparison applies to the word of every representative, whether z itself or a D5 image was among the actual selected points.

At θ=18° the orbit is a regular decagon and its five obligatory squared orbit lengths are r²h, for h in

    (2−φ, 3−φ, 1+φ, 2+φ, 4).

They are exactly the two same-chirality and the three distinct cross-chirality values. The five radial word values are

    1+L u²+L u c,
    c∈(−1, 1−φ, 0, φ−1, 1),       u=r/√L,    r²=L u².

If two of these radial values coincided with two decagon values, increasing order would give i<j and a<b, with u=v/w, v=c_j−c_i and w=h_b−h_a, and would force

    w² + L v c_i w + L v²(1−h_a)=0.

For all 100 choices the two Z[φ] coefficients are not both zero modulo 5. This is checked in Python, JS and by `PentAudit.halfSectorHundred` in Lean. Consequently the two five-element sets intersect in at most one label, already requiring at least nine shorter labels. This finishes the one-orbit bound for all θ.

## 3. Exact two-orbit geometry

If there are two off-axis orbits, both words together use exactly seven shorter levels, with distinct disjoint two-element omissions. Thus every shorter value, including S, is in the union. We will bound the **total** number of selected off-axis points by five, not just the count in each orbit.

Every pair system uses four linear rows in six elementary gaps. There are 105 unordered pairs of disjoint omissions (`binom(7,2) binom(5,2)/2`). Their kernels have dimension two. Use reduced row echelon form with the two free gaps as parameters; both are strictly positive, so divide all the gaps by the second and denote the first divided by the second by t>0. The resulting normalized gaps are affine functions of t, and the actual gaps are their common positive multiple λ. Requiring all six normalized gaps to be strictly positive gives an open interval, possibly unbounded, by intersecting linear half-lines. Exact signs in K give 41 nonempty intervals. There is no endpoint case because distinct labels require all six gaps strictly positive. The labels after dropping base and scale, obtained by cumulative sums of these six gaps starting at zero, are W_0(t),…,W_6(t).

Let m,r be respectively the mean and one tenth of the squared-deviation sum of the first word in W, and m',r' for the other. Put N=m−m', Q=r−r'. Let b be the actual smallest union label. The two moment equations are b+λm=1+λ²r and b+λm'=1+λ²r'. Both N and Q are nonzero polynomials in every positive case. If Q(t)=0 for an actual configuration, N(t)=0; the audit finds 22 possible common roots (each the sole linear gcd root of its case) and each is outside the strict interval. The other 19 gcds are constant. Thus λ=N(t)/Q(t)>0 in every true configuration. Writing D_j for the j-th actual squared distance label, we have the polynomial numerators

    Q² D_j = L_j := Q² + N² r + N Q (W_j − m).

Exactly one j has D_j=S. For each j compute P_j=L_j−S Q² and remove all factors it shares with NQ, iterating polynomial gcd until coprime. This never loses the actual t, where both N and Q are nonzero. No resulting side polynomial is identically zero. Exact post-stripping degree counts among 41·7=287 polynomials are:

| Degree | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Count | 14 | 28 | 182 | 0 | 63 |

The 14 constant nonzero polynomials allow no actual root. All other roots are conservatively allowed in the edge tests; neither real-root isolation nor a numerical root cutoff is used.

### Polynomial graph certificate

From the first two normalized gaps U,V of each word, take normalized coordinates `(X,Y)=((U+V/2)/S,V/4)` with `Y=sin(72°) y`. The squared norm is `X²+4Y²/L`. The actual representative is λ times these weighted coordinates. Reflection changes the sign of Y. For k-th rotation use

    X' = c_k X − z_k Y,  Y' = (L/4) z_k X + c_k Y,
    c_k = (1,(φ−1)/2,−φ/2,−φ/2,(φ−1)/2),
    z_k = (0,1,φ−1,1−φ,−1).

Thus all 20 distinct labeled orbit positions can be represented by pairs of affine polynomials in t. For a potential edge ab let w_ab be the weighted squared difference of those normalized coordinates. A true edge has squared distance equal to a pool label, so one of the seven polynomials `L_j − N² w_ab` vanishes at the actual t. For a fixed nonconstant side polynomial P, declare ab an edge in a **supergraph** whenever some gcd of P with these seven polynomials is nonconstant. A true edge cannot be missed: the minimal polynomial over K of the actual t divides both. If an edge polynomial is identically zero then its gcd with P is P. Spurious edges arising from different roots of P, or from roots outside the strict interval or off the real line, only enlarge the supergraph; a clique in the actual configuration must still be a clique in the enlarged graph.

Of the 273 supergraphs the exact maximum-clique distribution is

| Maximum clique order | 1 | 2 | 5 |
|---|---:|---:|---:|
| Number | 126 | 133 | 14 |

The Python audit uses 24 rotation/reflection types, verifies that their masks partition all 190 pairs and checks polynomial constancy on each mask. The independent JavaScript version forms the 190 pairs separately, uses Q(√5) coordinates and computes cliques by explicit extension in the adjacency graph. Each graph has clique number ≤5, as claimed. Together with Sections 1–2 this proves the off-axis bound and hence the stated theorem.

## Reproduction and limits

- Run `python3 audit_exact.py` and `node audit_independent.js`. Both use standard-library / language-native exact integer or rational arithmetic; neither reads external data or uses floating-point tolerances.
- `LocalAudit.lean` is a standalone stock Lean 4.33.1 `Init` audit of the bounded dual / arithmetic checks, not a Lean proof of the geometry, polynomial clique classification, or official leaf. See actual process logs in `ExactAudits.txt`. Nine Lean declarations ran successfully (only `propext`): the modular check, the thirteen pair dual certificates, and seven groups of fifteen triple dual certificates.
- The bound uses the strict isolation of the five diameter pairs. It does not apply with extra diameter incidences, more than seven shorter labels, or an arbitrary nonregular diameter five-cycle.
