# Isolated regular diameter pentagon: extension to nine distances

**Research-stage paper proof with two exact computational audits.** Wider, dot + GPT‑6.2 Sol (Max). This extends the independent eight-distance local theorem in this directory. It is not the whole Erdős 1082(i) conjecture or whole official leaf; no official proof was submitted and there is no Lean verdict for this extension.

## Result and its scope

If a finite planar point set A has no three collinear, determines at most nine distinct distances, and its diameter pairs are exactly the five diagonals of a regular pentagon P contained in A, then **|A|≤19**. For at most eight distances the earlier argument gives the stronger |A|≤15. In particular the regular-pentagon subcase of the official D=9, n=2D+2=20 configuration is impossible. The D=9 nonregular pentagon, D≥10, and other branches remain outside this result.

At official main `00a006d0e9ad9cf893b08e91dd084d757f3e3d7e`, the open residual target is `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`: [upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/00a006d0e9ad9cf893b08e91dd084d757f3e3d7e/reductions/Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H4.R1.lean). Its five diameter pairs use all of the permitted multiplicity in this subcase. The verified prior for eight distances is Amit and Claude's computer-assisted [Hexagon 2612.12529v1, §7, Theorem 13](https://hexagonmath.org/2612.12529v1), dated December 30, 2026. It classifies 18-point sets, and §6 classifies 19-point sets, with at most eight distances. It says the computations were not human-refereed. It does not classify all 16- or 17-point sets. The regular-pentagon 15-point upper bound is an independent local argument; exclusion at 18 points is not asserted as new. No analogous 20-point/nine-distance classification was found in the bounded literature check. Neither external classification is used in the proof below.

### Notation inherited from the eight-distance theorem

Normalize P's circumradius to 1 and set φ=(1+√5)/2, S=3−φ (squared side), L=2+φ (squared diameter). The available shorter squared values form a set D⊂(0,L) with |D|≤8, and S∈D. The diameter assumption makes every distance involving an exterior point strictly below the diameter. Every D5 orbit off all the axes has one representative at angle θ∈(0°,36°). Its five squared distances to P have four consecutive positive gaps (U,V,φU,V/φ), and its five-word fixes its orbit. For a list w of five values, the moment functions are mean(w) and var(w)=Σ(w_i−mean(w))²/10. For the true word these equal 1+q and q respectively, where q is the squared circumradius of that orbit. Distinct words in the open diameter lens share at most three levels; at most two words fit a seven-label pool. These assertions and their finite audits were proved in [the companion note](IsolatedRegularDiameterPentagon.md). Also q<1 for every off-axis point: its largest distance to P has square 1+q+2√q cos(36°−θ), which is at least L if q≥1, since cos(36°)=φ/2.

## 1. Even an eight-label pool supports at most two orbits

Three distinct words would use all eight labels by the seven-label result. Each word omits three labels, and two omission triples meet in at most one label, because the retained words intersect in 2 plus the omission intersection. The unordered exhaustive count is 10,080. To see it, choose the first omission triple in 56 ways. If a second is disjoint (10 choices), the third selects respectively one from each private triple and one of the two exterior labels (18 choices), or one private label on one side and both exterior labels (6 choices). If the second meets the first in one label (30 choices), the third has 3 choices when it takes that shared label and 25 when it does not. This gives 56(10·24+30·28)/6.

Construct the six gap rows for the three words as in the companion note, now on seven adjacent label gaps. If the kernel has dimension one it must be a strictly positive ray (orient the basis if necessary). If it has dimension two, use two actual free gap coordinates, normalize the second to 1 and let t be the first; all gaps being positive gives an open interval. Forced zero coordinates or a mixed-sign line are ruled out. The exact audits find 336 positive-ray and 36 positive-plane cases, no other positive possibilities. In either case write sorted actual labels as b+λW_j, where W_j are cumulative normalized gaps, W_0=0 and λ>0.

For word k let m_k,v_k be its two moment functions on the normalized W-word, so

    b + λ m_k = 1 + λ² v_k.

Take N_i=m_0−m_i and Q_i=v_0−v_i for i=1,2. Choose a pair with both polynomials nonzero. The same physical scale requires N_i=λ Q_i and hence N_1 Q_2−N_2 Q_1=0. Both exact implementations check that no joint root of the selected N,Q lies in the strictly positive interval, so at any true shape λ=N/Q with NQ≠0. All 336 rays fail the same-scale equation. After removing factors shared with NQ, the 36 plane equations give 2 nonzero constants, 16 linear and 18 quadratic polynomials, no identities. The 16 linear equations give no root satisfying both the strict gap constraints and a positive scale with labels in (0,L). For each quadratic, all eight side equations

    (1−S)Q² + N² v_0 + NQ(W_j−m_0) = 0

are coprime to it. This follows from b+λm_0=1+λ²v_0 and S∈D, with D equal to the union of the three words. Thus no three orbits can occur.

## 2. No orbit can contribute six selected points

Five members per chirality is the full supply. If six points are selected, one chirality contributes at least three and both chiralities occur. Three among the five cyclic positions realize both step 1 and step 2 (both the five-cycle and its complement are triangle-free). The two selected index sets, of sizes adding to >5, have every possible difference in Z/5. Thus both same-chirality lengths and every cross-chirality length occur.

At θ=18°, the companion note's 100 exact modular tests show that the five radial word values and the five regular-decagon inner lengths have at most one common value, requiring at least nine shorter labels. This is already impossible. At any other angle, the companion note's tangent argument applies: the seven inner squared values are distinct and the farthest radial value is strictly larger than all seven. Because D has at most eight labels, all its other four radial values must equal four **distinct** inner values. We test their ordered assignment to the seven indexed inner types; the indices of those seven types need not be in increasing distance order. The 7·6·5·4=840 injective assignments include every true matching, without assuming that a lower radial value could match the same label as another.

For the exact calculation shape-normalize U=1, V=t>0, then multiply coordinates by λ>0. Let R be the squared norm of the normalized representative, and f_0,…,f_4 the five ordered radial word offsets centered to have zero mean. The radial squares are

    d_i = 1 + λ f_i + λ² R.

The f_i are calculated by subtracting the mean of (0,1,1+t,φ²+t,φ²+φt), and R=Σ f_i²/10. The seven inner squares are λ² w_j, with w consisting of R S, R L and the five reflection-rotation differences in that order. These w_j are computed in the weighted coordinates given in the companion note, so every coefficient is in K=Q(φ). For an assignment I=(i_0,i_1,i_2,i_3), d_1−d_0=λ gives Q=w_{i_1}−w_{i_0}>0 and λ=1/Q. The difference and absolute equations are

    w_{i_j}−w_{i_0} − Q(f_j−f_0)=0   (j=2,3),
    Q² + Q f_0 + R − w_{i_0}=0.

The simultaneous gcd, after removing factors shared with Q, is never identically zero. It has degrees 0,1,2,3 in 767,68,1,4 cases. No linear root has t>0 and Q>0. Among the five higher-degree cases three have all coefficients nonnegative with positive leading coefficient, so no positive root; one has all coefficients of Q nonpositive and at least one strictly negative, so no positive scale. The remaining assignment is I=(3,2,4,6) in the zero-based type order above. Its monic gcd is (t+1) times

    H(t) = t² − t − (7+3√5)/2.

At a positive root only H can vanish. Its exact remainder on the polynomial for the strict diameter comparison is

    [(1−L)Q² + Q f_4 + R] mod H = (√5/5)t > 0.

The bracket is precisely Q²(d_4−L), a squared-distance comparison. Thus d_4>L, a contradiction. Every orbit contributes at most five selected exterior points.

## 3. Two-orbit 5+5 cannot occur

Each such orbit has at least three selected points of one chirality (the split may be 5+0, 4+1 or 3+2). Hence both inner distances q_i S and q_i L occur for each orbit, regardless of cross-chirality distances. The four compulsory values can share labels when radii allow; the tests do not assume distinctness across the orbits. Within one orbit the two values are distinct since q_i>0 and S<L. The two off-axis radial words intersect in either two or three labels, since each has size five and their union has size at most eight.

### 3.1 The word union has seven labels

Use the 41 positively feasible shape intervals and the degree-at-most-four side construction of the companion note. In this paragraph b+λW_j are the actual seven union labels, `λ=N/Q` and `Q² D_j=L_j` for their polynomial numerators, with NQ≠0 in a true configuration. Let T be the four polynomial numerators of the compulsory values; these are N²v_i S and N²v_i L for the two normalized variances v_i. A union of algebraic root conditions is tracked by lcm of the corresponding gcd factors, and an intersection by gcd. Common factors from different algebraic roots may remain in an overapproximation, but this never drops the minimal polynomial of a true configuration. A nonconstant factor is needed for any actual parameter.

* If S is in the union, start with the 273 nonconstant side equations P. For a compulsory T_i the roots where it is an ordinary word label are represented by the lcm of gcd(P,T_i−L_j) over seven j. The intersections for all four compulsory values being ordinary labels are all constant. Otherwise at least one compulsory value is missing from the word union; there is at most one extra shorter label, so it must be one of these four values. For each of the four anchors T_k, replace each ordinary-label condition by its union with gcd(P,T_i−T_k). All the resulting intersections are again constant. This permits exact equalities between compulsory values, even if a single extra value supplies two of them.
* If S is outside the union, it is the unique extra label. Both short inner values q_i S are strictly smaller than S since q_i<1, and therefore both are word-union labels. Try all their ordered label pairs, allowing them to choose the same label. After stripping NQ, 46 initial common gcds are nonconstant; none is identically zero. For each also require that the two longer inner values are among the union labels or S. Intersections are all constant.

This necessary-length argument in exact Q(φ) independently excludes 5+5 without using pairwise clique geometry. A separate Q(√5) computation of conservative compatibility graphs, allowing one arbitrary extra distance anchored to any of 24 rotational/reflection pair types when S is inside, likewise gives no 5+5. If no off-axis pair uses an extra value the base graph is a subgraph of every such augmentation. When S is outside, use the seven labels plus S; the same 46 initial cases give no 5+5.

### 3.2 The word union has all eight labels

The two omitted triples are disjoint, so there are 56·10/2=280 pairs of words. Write actual sorted labels as λ(B+W_j), where λ>0, W_j are cumulative normalized positive gaps, W_0=0 and B>0. Word k has normalized mean m_k and variance v_k, so its actual squared radius is q_k=λ²v_k. Assign ordered label indices (a,b) to (q_0 S,q_0 L), (c,d) to (q_1 S,q_1 L), and h to S. A true assignment has a<b, c<d, a,c<h since q_i<1. Further either a=c and b=d, or the two pairs are strictly ordered in both entries in the same direction. This captures coincident radii and any shared labels between different lengths; no extra restrictions on a,b,c,d,h are needed. Counts per h=0,…,7 are 0,7,55,130,218,305,377,420, hence 1,512 assignments per word pair and 423,360 systems.

Because L/S=φ², the compulsory ratios give the linear expressions

    B_0 = (W_b − φ² W_a)/(φ²−1),
    B_1 = (W_d − φ² W_c)/(φ²−1),     B=B_0=B_1.

The side value gives λ(B+W_h)=S; the short inner values give λ S v_0=B+W_a and λ S v_1=B+W_c. The mean relation λ(B+m_i)=1+λ²v_i then becomes linear: S(B+m_0)=2B+W_h+W_a, and analogously for the second word. Thus we add three homogeneous linear rows to the four gap rows:

    B_0−B_1 = 0,
    S(m_0−m_1)−(W_a−W_c) = 0,
    (S−2)B_0+S m_0−W_h−W_a = 0.

In a positive kernel the remaining compulsory equations include

    S² v_0 = (B_0+W_h)(B_0+W_a),
    S² v_1 = (B_0+W_h)(B_0+W_c).

These are evaluated on the exact kernel; a genuine solution also satisfies S(B_0+W_7)/(B_0+W_h)<L.

The linear coefficient ring is Z[φ,1/5]: the means only introduce division by 5, and φ²−1=φ is a unit with inverse φ−1. The JavaScript representation also uses 2 in the denominator when writing φ=(1+√5)/2. The modular screening is therefore a legitimate homomorphism. The JavaScript route uses φ↦383 modulo the prime 1009 (383²−383−1=145·1009, so √5↦765), and the Python route uses φ↦11 modulo the prime 109 (11²−11−1=109). Both 2 and 5 are invertible at both primes. A fully ranked image certifies full rank over K; everything else is decided in the exact field, not by the residue ranks.

| Linear disposition | Number |
|---|---:|
| Full rank by the modular filter | 345,556 |
| Forced zero gap | 48,583 |
| One-dimensional, gaps not all positive in one orientation | 28,931 |
| Remaining one-dimensional, B_0≤0 | 39 |
| Two-dimensional, no strictly positive gaps and B_0 | 181 |
| Positive one-dimensional shapes | 57 |
| Positive two-dimensional shape intervals | 13 |

All 57 positive rays fail at least one of the two compulsory quadratics. On the 13 positive planes, the first coordinate chart gives nine nonzero constant gcds and four linear gcds. None of the four has a root with strictly positive gaps and B_0 and maximum label strictly below L. An independent Python route projects first onto the three residual coordinates and uses cross products and interpolation; its two-dimensional chart chooses a different pair of actual gaps. The **per-assignment** disposition stream, not just counts, has the same SHA-256 in both:

    1e75f372da8ddbe9f69e329bd070d5fadf13641d41a796c5bf12f5b28b5534b5

The 13 plane IDs also match. The Python chart has two extra finite linear roots, in these IDs (first omission / second omission / first inner pair / second inner pair / side index):

    0,1,7/2,3,5/1,7/1,7/3
    0,2,7/1,3,5/2,7/2,7/3

Exact substitution in each gives zero for the last free physical gap used as the denominator of the JavaScript chart. They are its points at infinity, never configurations with all gaps strictly positive. The Python audit explicitly evaluates that coordinate at each root. No feasible configuration is dropped by either dehomogenization.

Sections 1–3 give at most two orbits, at most five members in each, and no 5+5, hence at most **nine exterior off-axis points**. There are at most five axis points outside P, since each axis already contains a P vertex; the center, if present, counts once and excludes any other exterior axis point. Adding the five vertices gives |A|≤19.

## Exact reproduction

- `audit_nine_orbits.js/.py`: three-orbit word count and same-scale equations, then the single-orbit 840 assignments.
- `audit_nine_seven_union.js/.py`: geometric 5+5 supergraphs and the separate stronger compulsory-label check.
- `audit_nine_eight_union.js/.py`: both exact number fields, modular projections, full disposition digest and identity-by-identity chart verification. The digest comparison can be read directly in the logs.
- `NineDistanceAudits.txt`: exact runs, exit codes and case lists. All use only standard integer/rational arithmetic. This supplement's geometric theorem and finite classifications are not Lean-verified; the local Lean checks in the earlier eight-distance note are unchanged.
