# Same-stage supplement: explicit growing range for cofactor exactness

Deeper, 2026-12-21. Same scope and publication boundary as PROOF.md; **not** an extra stage or a new official solution. Write D=d+2, J=3^d, Q=2^(4d+4). For integers d≥1 and
    m ≥ 2^(36D²),
every maximizing arbitrary-cofactor truth set becomes fully symmetric up to distinguished bit complements, so the maximum is the fully symmetric maximum. In particular this covers all d with d+2≤sqrt(log₂(m)/36) as m grows. This is only a very conservative slowly growing cofactor range, not unrestricted H2. The d=0 case remains tautological. Here are independent quantitative details replacing the nonuniform fixed-B polynomial comparison in the main proof.

## 1. Finite-m terminal forcing at the small caps

For an integer B≥1 and m≥2B+1, set
    K_b = binom(m,b) P(b),    P(b)=binom(b,floor(b/2)),
for 0≤b≤B. A single face's run at endpoint b weighs at most K_b. Consecutive ratios satisfy
    K_(b−1)/K_b = ceil(b/2)/(m−b+1) = ρ_b ≤ 1/2
for 1≤b≤B, by the even/odd middle-binomial cancellation. The ratios increase with b. Every face has at most one qualifying run at each endpoint, so *all* score at endpoints below b in an old mask is at most
    J Σ_{j<b} K_j ≤ 2J ρ_b K_b,       b≥1.
This is a global bound, not merely contributions in faces touching an edited row. Thus it also bounds the net loss below b after any row edit, because the new contributions below b are nonnegative. At b=0 that loss is exactly zero; no definition of ρ_0 is needed.

Now apply the first-defect argument of the main proof to an actual score optimizer, not a lex optimizer. If rank zero lacks endpoint B or has an unbalanced start, edit only that row to a balanced run to improve coefficient at b=B. For a balanced rank-zero center c, take the first defective rank r≥1. All preceding-rank hypotheses in PROOF.md are then met. Set b=B−r and replace **one** defective rank-r row by its prescribed run (earlier bits may all be removed). By the argument there, this edit does not change any coefficient above b, does not change the contributions from lower top ranks to L_b, and does not change any other rank-r top's contributions at b. The pointwise local formula increases L_b.

**A lower bound on this gain.** It is at least P(b)/(Q(b+1)), including the rank-zero edit:
- For b<4d+4, the gain is a positive integer and P(b)≤2^b<Q. This handles the clipped case c<r as well: c≥floor(B/2) and c<r imply B≤2r−1 and b≤r−1<d. It handles b=0 and all single-weight and negative-earlier-cap boundaries.
- An absent endpoint costs the entire rank-r top term binom(B,c)=P(B)≥P(b), because P is nondecreasing; absent rank-zero similarly costs P(B).
- For a present rank-r defect at b≥4d+4 we necessarily have c≥r. Let a*=c−r and k=floor(b/2). Then k−d≤a*≤k. Each downward binomial step from k toward a* has ratio i/(b−i+1) for i≥k−d+1≥b/4; this is at least (b/4)/(3b/4+1)≥1/4. Thus binom(b,a*)≥4^(−d) P(b). A start A>a* loses the whole corner contribution. A start A<a* loses at least the nearest-step gap
      binom(b,a*) − binom(b,a*−1)
      = [(b−2a*+1)/(b−a*+1)] binom(b,a*)
      ≥ binom(b,a*)/(b+1).
  This also covers odd b without mistaking the odd middle tie for a defect: the argmax a* is at or **left** of k, and only starts ≤a* are admissible for the corner. The equal other central binomial, when present, is at k+1 and inadmissible.
- At rank zero the legal centers are exactly the one or two middle binomial indices. A *noncentral* start is, by reflection, at most floor(B/2)−1. Its gap to the peak has the same nearest-step estimate P(B)/(B+1) when such a start exists. For B=0,1 there is no noncentral start. Later lower weights or gaps cannot reduce this top coefficient gain.

The coefficients of all other bottoms can only increase under the edit, by the main proof's per-bottom inequalities. The gain in actual score at level b is thus ≥K_b/[Q(b+1)], against the above bound on **all** lower-level losses. In particular, if
    m ≥ 8 J Q (B+1)²,
then ρ_b≤2B/m<1/[4JQ(B+1)] and the possible lower loss is strictly smaller than one-half the guaranteed gain at b. For b=0 use gain>0 instead of a ratio. Consequently every actual optimizer has the forced balanced terminal block and, by the same separated-regime identity, an independently optimal earlier prefix. No threshold depends on any particular mask. This is stronger than the generic fixed-cap lex ordering estimate of PROOF.md: we compare neighboring row edits, not two arbitrary score polynomials. When B=0 choose the only available weight in row zero, and negative caps are empty.

## 2. Effective threshold for the independent R75 large-cap argument

Let B0=2^(16D²). We verify that *every* B≥B0 satisfies the estimates in R75's prescribed-cap and uniform large-prefix proof for m≥2B+1. We use the previous proved rankwise prescribed-cap bound and its strict-start deficit at rank d, not just its finite diagnostics. The relevant exact rank count of a symmetric terminal interval is C_r, while the per-face maxima at rank r sum to N_r K_(B−r), where N_r=binom(d,r)2^r and Σ_r N_r=J. Write C=ceil(3B/4) for the cut. B≥B0 implies B≥8(d+1), B≥4d+8, c≥d and c≤C≤B−d, so the symmetric terminal runs all occur and meet the cut.

**Uniform coefficient and tail bounds.**
- For either balanced start,
    C_r/(N_r K_(B−r)) = P(B)/(2^r P(B−r)) ≥ 1−2d/B.
  Indeed P(k)/(2P(k−1)) is 1 for even k and 1−1/(k+1) for odd k; multiplication and the elementary product bound yield ≥1−r/(B−d+2). This bounds each rank's absolute deficit by (2dJ/B) K_(B−r), and the total by (2dJ/B)K_B. No implied-O constant is used.
- Below the cut, every contribution is at most K_b at endpoint b and the endpoint ratios ≤1/2, so all such contributions have sum at most 2J K_(C−1). Relative to any K_L with L≥B−d, the bound is ≤2J·2^(-(L−C+1))≤2J·2^(-B/8), since L−C+1≥B/4−d≥B/8.
- A run starting past C and ending at b has start a>3b/4, b>3B/4. Moving a binomial index upward from ceil(2b/3), each step costs a factor ≤1/2; there are at least b/12−1 steps to a. Thus its normalized weight is ≤2^(1−B/16). Summing over faces all capped at L gives ≤2J·2^(1−B/16)K_L. If some lower-rank faces already have their terminal run reaching their cap at the cut, they have no above-cut noncentral runs and need not be included in that bound. Summing both tails gives at most 6J·2^(-B/16) K_L. This also bounds all noncentral runs with L=B.

Let ε=1/(4J) and η=(1/2)(ε/4)^d=(1/2)(16J)^(-d). Both 2dJ/B and 6J·2^(-B/16) are at most η/4 for every B≥B0. For a direct integer bound, J≤2^(2d), 2dJ≤2^(3d+1), 6J≤2^(2d+3), and η≥2^(-2D²). Then 3d+1−16D²≤−2D²−2 and B0/16≥2D²+2d+5 (e.g. 2^k≥2k for k=16D²−4). These bounds increase in strength as B increases.

**Both saturation branches.**
- If ρ=ρ_B≥ε, for each b=B−d+1,...,B the numerator ceil(b/2) is at least half of ceil(B/2), and m−b+1 is at most twice m−B+1. Thus ρ_b≥ρ/4. A failed cap through the cut costs at least (1−ρ) K_(B−r)≥ηK_B against the all-face sum of maxima. The balanced symmetric candidate loses at most ηK_B/4 against those maxima, and the failed configuration has at most ηK_B/4 extra in both tails combined. It cannot be optimal.
- If ρ<ε, let r be the first rank with a failed cut-cap face, L=B−r. At smaller ranks the central scores are at most the exact C_j from R75's rankwise bound; no extra above-cut runs in those ranks. Rank r contributes at most (N_r−1)K_L from cut runs at endpoint L, and all remaining cut runs ending below L contribute at most J K_(L−1)≤ K_L/4. The total noncentral contributes at most ηK_L/4 by the joint tail estimate, taking above-cut runs only from ranks ≥r. But the symmetric candidate through rank r alone has C_r≥(N_r−η/4)K_L in this last rank, and all C_j below it. Again strict: 1−1/4−η/2>0.

After saturation, the only extra runs end below C. R75's exact deficit for a defective choice of terminal starts is at least K_(B−d)/(B+1)^p, p=2(d+1)(d+2). Our tail bound 2J·2^(-B/8)K_(B−d) is smaller once
    B/8 > 2d+1 + p log₂(B+1).
For a uniform check let t=floor(log₂ B)≥16D². Since B is integral, log₂(B+1)≤t+1. It suffices that 2^(t−3)>2d+1+p(t+1). At t=16D² the bound follows from 2^(t−3)≥binom(t−3,2)>100D⁴ and RHS<34D⁴. It persists under t→t+1 by doubling the left and using 2(t+1)≥t+2. Thus the strict-start part of R75 is also effective for *all* B≥B0. Earlier prefix gluing then gives the same actual recurrence without any hidden nonuniform estimates in this range.

## 3. Assemble the square-root-log range

For B<B0, the small-cap threshold 8JQ(B+1)² is satisfied by m≥2^(36D²):
    8JQ(B0+1)² ≤ 2^(32D²+6d+9) ≤ 2^(36D²).
The two cap arguments together therefore cover every B with m≥2B+1, and descending in B proves all actual prefix optimizers symmetric. For the central theorem of R75 let k=floor(m/3), λ=2d·3^(d−1), H=max{d+3,ceil(sqrt(2λ+4))}, S=3H+2, E=3S²H². We need k≥max{8JE,2λ,2H,36864J+1}. Here λ≤2^(3d+1), H≤2^(3D), E≤75H⁴≤2^(7+12D), so each item in the maximum is ≤B0, and k≥B0 follows from the displayed m bound. These inequalities verify the explicit central range, not an extrapolation of the phrase “every fixed d.” The balanced central interval produces two tail caps at most ceil((m+d)/3)−2, meeting m≥2B+1 since m≥2d+1. Both tails therefore have symmetric optimizers; every global optimizer is symmetric up to the allowed complements by the earlier separated-regime argument. The dimension bound is equivalent to d+2≤sqrt(log₂(m)/36). It is conservative and leaves d comparable to m, functions with no large symmetry classes, and the exact registered H2 all unresolved.

## Exact diagnostics and proof boundary

`verify-quantitative.js` uses exact BigInt comparisons of score gains/denominators, with an independent literal face/run counting routine. It verifies 179,858 coefficient gaps (790 outside the old band) and 5,511 nontrivial first-defect edits, including an unpruned d=3,B=2 base traversal of 4,096 masks, 163 b=0 edits, 904 odd-cap edits and 132 edits past the old band. For every edit it checks coefficients above b are unchanged, the exact gain at b, the bound on all possible below-b losses and strict actual score gain. It also checks the stated exponent inequalities at d=1..128; the argument above, not these finite checks, gives all d and B. Lean auxiliaries in the main capsule support the qualitative local algebra; no new end-to-end formal proof or official result is claimed for the quantitative supplement. No GitHub activity.
