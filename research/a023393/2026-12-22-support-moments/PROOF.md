# OEIS A023393 R1.H2: angular rank deficits and support moments for packing unit disks

**Status.** Partial research, not an official solution. The [official H2](https://lefttosolve.com/p/oeis-a023393.R1.H2) asks to exclude the following seven pairs of container radius and number of closed unit disks: (6,28), (7,39), (8,51), (9,65), (10,81), (11,99), (12,119). None of those seven exclusions is proved here. The old 27 ≤ a(6) ≤ 28 result was replayed independently for continuity, not counted as this result.

**New in this capsule.** A convex hull-gap deficit bounds the *rank profile* of interior radial weights. Combining it with convex majorization and a joint normal-cone moment bound on area and perimeter proves:

| Number of unit disks | Container radius at which packing is impossible | Status |
|---:|---:|---|
| 41 | 6.95 | Unconditional |
| 55 | 7.99 | Unconditional |
| 127 | 11.996 | Unconditional |

Every smaller radius is excluded by containment. The fractional cutoffs are not claimed optimal or novel in the literature. As additional normalized structural restrictions:

| Container radius | Number of unit disks | Boundary counts left after the argument |
|---:|---:|---|
| 8 | 55 | 16–20 |
| 9 | 70 | 17–25 |
| 10 | 87 | 18–27 |
| 11 | 106 | 22–29 |
| 12 | 127 | 29–31 |

These last rows mean that if a packing exists, a packing with the maximum possible boundary population has one of the listed counts. They do not say that every unnormalized placement has those boundary counts.

## 1. Normalization

Fix the center disk radius B = container radius − 1, and a finite set of N centers inside it with pairwise distances at least 2. Assume existence and choose such a set maximizing m, the number of centers on the circle of radius B. This is possible because the attainable counts are a nonempty finite set of integers. Every extreme point belongs to that circle. To see this, if an extreme point x is not on the circle, choose a supporting nonzero outward normal v at x. The change in squared distance to any other center y under x ↦ x + tv is 2t⟨v,x−y⟩ + t²|v|² ≥ 0. Move to the circle along the ray, contradicting maximality.

In addition, every center off that circle has radial norm < C := B − 4/B. Indeed, if a center at distance x ∈ [C,B) is moved radially to distance B, for a different center at radius s with angle γ the change of squared distance satisfies
```
(B − x)(B + x − 2s cos γ) ≥ (B − x)(Bx − s² + 4)/x ≥ 0.
```
The first inequality comes from x²+s²−2xs cos γ ≥ 4; it also holds for s=0 by substituting x²≥4. The second uses s≤B and x≥B−4/B. The moved center remains distinct from every other center because its distance stays ≥2.

Use [Oler’s inequality, in the form proved by Folkman and Graham](https://doi.org/10.4153/CMB-1969-096-7): N ≤ 1 + P/4 + A/√12 for minimum spacing 2, where P and A are the perimeter and area of the convex hull. If the origin is not strictly inside the hull, the configuration lies in a half disk through the origin, so (by monotonicity of perimeter for convex sets and of area) N ≤ 1 + B(π+2)/4 + πB²/(4√3). The checker verifies this last expression is strictly smaller than N in every case. Hence m≥3 and all directed polar gaps g_i between consecutive wall centers are in (0,π), with sum 2π. Every center on the wall is a hull vertex by strict convexity of the circle.

## 2. A rank penalty from the outer hull

Put d = 2 asin(1/B), the smallest angular gap between wall centers. Then m≤⌊2π/d⌋. Put u = √(B²−1)−√3. For an inner center at norm x≤u assign weight w=0. For u<x<C, assign w=2β(x)/d−1 where
```
β(x) = arccos((x²+B²−4)/(2Bx)).
```
On [u,C], β increases from d/2 to d, because the arccos argument decreases for x≤C≤√(B²−4). Equivalently the inverse branch (including an upper radius for w=0) is
```
ρ(w) = B cos z − √(4−B² sin²z),   z=(1+w)d/2.
```
It has ρ(0)=u, ρ(1)=C and is increasing and convex. For the convexity, the second derivative with respect to z is at least −B + B² cos(2d)/2 > 0, since d/2≤z≤d and the omitted squared term is nonnegative; the checker verifies B cos(2d)>2. Give wall centers weight 1 for angular accounting.

For two of these positive-weight or wall centers, let their radii be x≤y. Their angular distance is at least β(x) whenever x is inner: at fixed x the law-of-cosines angle bound is nonincreasing as y increases through [x,B], because the corresponding cosine has derivative (y²−x²+4)/(2xy²)>0. If both are wall centers use d. The positive-weight radii and walls differ by less than 2 (B−u<2 for B≥4), so their rays cannot coincide. Because their weights are at most 1, β(x)=d(1+w(x))/2 ≥ d(w(x)+w(y))/2. In a fixed wall gap, sum these pairwise bounds along the angular order of all positive-weight centers lying in the gap, with the two wall centers at the ends. If s_i is the total weight in that gap, then
```
g_i ≥ d(1+s_i),                 Σ_inner w ≤ 2π/d − m.
```

Write F(g) = (B/2) sin(g/2) + (B²/(4√3)) sin(g). A chord gives each perimeter term; triangular decomposition about the origin gives each area term. Oler becomes N≤1+Σ_i F(g_i). The function F is concave on [0,π]. Set μ=2π/m and R=1+mF(μ). Concavity first gives N≤R. Put
```
L(t) = F(μ)+F′(μ)(t−μ)−F(t),
ℓ(w) = L(max(μ,d(1+w))).
```
L is convex nonnegative and nondecreasing to the right of μ. Thus ℓ is convex nonnegative and nondecreasing on the relevant interval [0,π/d−1], with ℓ(0)=0 because d≤μ. The identity Σ_i(g_i−μ)=0 gives Σ_i L(g_i) ≤ R−N. Within each wall gap, L(g_i) ≥ ℓ(s_i) ≥ Σ_{j in gap} ℓ(w_j). The last inequality follows from convexity with zero value at zero: for a,b≥0, ℓ(a)≤[a/(a+b)]ℓ(a+b) and ℓ(b)≤[b/(a+b)]ℓ(a+b), then induct. The total s_i is in domain because d(1+s_i)≤g_i<π. Consequently the descending weights w_1≥w_2≥… obey
```
Σ_j ℓ(w_j) ≤ R−N,            j ℓ(w_j) ≤ R−N.
```
In the verifier, any rational threshold c_j≤1 with j ℓ(c_j)>R−N is an upper bound for w_j. If no such strict verified cap is found, cap with 1. A decimal bisection only chooses candidates; every nontrivial cap is separately checked. This inequality is a necessary condition, not an assumption of equal wall gaps.

## 3. Inner hull test with shifted ranks

After deleting m wall centers and e of the largest inner weights, q=N−m−e centers remain. Write T for a proposed upper bound on their largest weight and W for a verified upper bound on their total weight. Use caps u_j = min(T,c_(j+e)). All q centers lie in the radius ρ(T) disk and in the radius C disk.

For any fixed 0<λ≤u, let
```
Jλ(r) = ∫_0^{2π} max(0,r cos t − λ) dt
      = 0 if r≤λ; 2(√(r²−λ²)−λ arccos(λ/r)) if r>λ.
```
Jλ is increasing convex: it is an integral of monotone positive-part functions for cos t≥0 and is zero in the other directions. Let b be the number of vertices of the remaining hull, and suppose it is noncollinear, which follows here from q>C+1. The support function of the hull is at most λ plus the sum of the b positive spikes of its vertices. Cauchy’s formula P=∫H gives
```
P ≤ 2πλ + b Jλ(u) + Σ_j Φ(w_j),      Φ(w)=Jλ(ρ(w))−Jλ(u).
```
The last sum can run over all remaining centers, not only vertices, by nonnegativity. The function Φ is increasing convex with Φ(0)=0. Greedily fill the descending caps u_j up to total W, with at most one partial cap. The greedy vector dominates every competitor in every prefix sum because its first k entries sum to min(W,Σ_{j≤k}u_j). Therefore it maximizes Σ Φ. For an elementary proof of the last implication, interpolate Φ by a piecewise linear convex increasing function through the union of the two finite profiles and zero. It is a nonnegative linear combination of x and hinges max(x−t,0). For a sorted profile the sum of hinges is the maximum over prefix lengths k of its prefix sum minus kt, so every term is dominated by the greedy profile.

A second perimeter bound for a b-vertex hull in a centered radius ρ(T) disk is P≤2bρ(T)sin(π/b). Each vertex supports over an arc of angular length its exterior angle, contributing at most 2ρ(T)sin(exterior-angle/2) to the integral of support. Exterior angles sum to 2π, so apply Jensen. In particular b≤⌊πC⌋ since all b sides are at least 2 long and P≤2πC. With the usual polygonal isoperimetric inequality A≤P²/(4b tan(π/b)), Oler implies
```
2b ≤ P,          q ≤ 1+P/4+P²/(4b tan(π/b) √12).
```
Choose the smaller of the two upper perimeter bounds. If this rules out every b in [3,min(q,⌊πC⌋)] under candidate T, then the largest remaining weight must exceed T. Delete it, reduce the budget W by T, increment e, and repeat with the shifted caps. For the terminal step use T=min(W,c_(e+1),1), an unconditional bound on the largest remaining weight. Exclusion there contradicts existence for the original m. An omitted m is not excluded by the replay.

## 4. Joint normal-cone moments

A stronger alternative avoids combining separate extremizers for area and perimeter. Write H(θ) for the hull support function. Each vertex p of norm r is active on a normal cone interval I with length α ∈ (0,π). There H=r cos(θ−arg p), with derivative H′ on the interval interior. Then
```
P = ∫ H,              2A = ∫ (H² − H′²).
```
For the second identity in the polygon case, on each cone H″=−H, so H²−H′²=−(HH′)′. At each endpoint θ_i, the jump H′_+−H′_- is the length of the corresponding edge since consecutive vertices differ by that length in the directed tangent θ_i+π/2. The sum of H(θ_i) times edge length is twice the (signed decomposition of the) area, by the usual planar determinant formula. The proof does not require that the residual hull contains the origin.

A cone of width α contributes at most 2r sin(α/2) to P and r² sin α to 2A: integrate cos and cos(2·) over I, and maximize the factor involving its midpoint. The second estimate uses α≤π. For t>0 define
```
f_r(α) = r/2 sin(α/2) + r²/(2√12) sin α,
G_t(r) = max_{0≤α≤π} (f_r(α) − tα).
```
Oler and Σα=2π imply q ≤ 1+2πt+Σ_vertices G_t(r). Function G_t is increasing convex in r≥0, since it is a pointwise maximum of nonnegative combinations of r and r² up to constants in r. Thus Ψ(w)=G_t(ρ(w))−G_t(u) is increasing convex, Ψ(0)=0, and the same greedy profile gives the alternative bound
```
q ≤ 1+2πt + b G_t(u) + Σ_j Ψ(greedy_j).
```
The maximum in G_t has a closed interval evaluation. With a=r²/√12 and k=r/4, put x=cos(α/2). The derivative at α equals a x²+kx−a/2−t and decreases strictly with α on (0,π). If its positive root exceeds 1, the maximum is at α=0; otherwise use that root. Equivalently clip the positive root at 1. Set y=√(1−x²); evaluate
```
G_t(r)=(r/2+a x)y−2t atan(y/x).
```
All relevant radii exceed zero and t>0, so this positive root cannot be zero. The replay uses rational t's, with no numerical optimizer in the proof. For each b it is enough that the perimeter/area test **or** this joint moment test yields a contradiction. The earliest version of this capsule without the joint test had the weaker cutoffs 6.93, 7.975, and 11.992.

## 5. Verification and scope

Run `python3 -I -B verify.py` (standard library, assertions on). It uses outward integer intervals of mesh 10^-24, integer square-root bounds, alternating Taylor enclosures, and Machin’s identity for π. W is rounded upward on a 10^-7 grid. All the trial support parameters and deletion thresholds are exact decimals; they are certificate data, not floating-point premises. The verifier checks all possible inner hull counts (1,664 comparisons). The narrowest printed positive margin among them is at least 0.000157; comparisons for the outer hull and rank caps are also checked exactly.

`Replay.lean` separately kernel-checks five general auxiliary lemmas (rank, two-term and finite-set convex charge, deletion budget, summed angular dual bound) on Lean 4.33.1 with Mathlib and `--trust=0`. It does not verify Oler, the disk geometry, the interval program, or the exact H2. The geometric proof is a written argument using Oler and classical polygonal isoperimetry, with the finite real comparisons certified by an independent arithmetic replay.

Earlier internal A023393 notes developed a one-threshold counted-gap bound and an unranked convex-support estimate. This capsule extends those tools rather than attributing all ingredients to this round. For the earlier r=6 baseline, the annulus and anti-Monge replays reported 368 annulus boxes, 10,201 angular inequalities, and 490,003 exhausted branch nodes, relying on [Fodor’s 13-congruent-circle theorem](https://emis.muni.cz/journals/BAG/vol.44/no.2/b44h2fod.pdf). That proof rules out 29, not the required 28. No GitHub reads or writes or official submissions were performed for this capsule.
