# V677: exact outer-angle elimination for the two remaining chart shapes

This concerns physical chart modes on the middle radial band [3.785,3.793), specifically shapes 14 and 17 of the exact V638 atlas. It is a projection theorem and a necessary coupled inequality, not exclusion of these four remaining modes. No proof or benchmark was run on lean for this note.

Write P=π, and let δ be the minimum phase separation of two radius-R outer points, R=5013 thousandths. For a high or medium inner ray u at phase θ_u write γ_u for its minimum separation from any outer ray. The seven outer phases x₀≤⋯≤x₆ are cut at high ray H of phase zero. Because r₀≤1.2 and r₁≤1.7 here, their radial difference from R already exceeds 2, so neither of the two low points imposes an outer constraint. For the other five inner rays the radial/cosine relation is nonnegative before clipping at Q=1, so γ_u is a true exact separation threshold for those pairs, even in the zero-angle case. Assume the inner points satisfy their own pair constraints independently.

For each pair (u,i) the chart determines whether u occurs before or after outer point i. Define e(u,i)=1 if u is after i and 0 otherwise. The weak chronological inequality plus projective angular separation are equivalent to

`θ_u+γ_u−P e(u,i) ≤ x_i ≤ θ_u−γ_u+P(1−e(u,i)).`

Take the maximum of these lower endpoints as L_i and the minimum of upper endpoints as U_i, also imposing 0≤x_i≤P as needed; the high anchor with θ_H=0 and e(H,i)=0 already imposes those bounds. A zero separation permits a tie; we use closed intervals throughout. The seven outer-to-outer conditions are equivalent to adjacent separation along the circular order, including x₀+P−x₆≥δ: all other distances around the projective circle are sums of nonempty positive-adjacent parts in both directions.

Let d(i,j)=(j−i) mod 7 in {0,…,6} and w(i,j)=1[j<i]. The exact feasibility criterion is 7δ≤P and all 49 inequalities

`L_i+d(i,j)δ−P w(i,j) ≤ U_j.`

Necessity is obtained by adding the d(i,j) adjacent inequalities along the clockwise route. For sufficiency put x_j=max_i(L_i+d(i,j)δ−P w(i,j)). Terms i=j prove the lower bound and all 49 inequalities give the upper. Extending the path from any i to j along the next clockwise adjacent edge agrees with the path to j+1, unless its endpoint returns to i. In the return case the extended weight is 7δ−P≤0 while the length-zero path has weight 0. In either case the maximum for the next phase dominates the previous maximum plus the required adjacent edge weight (δ, or δ−P at the seam). Thus these x_j satisfy all outer conditions, providing the claimed projection against the pre-existing valid inner configuration.

Substituting the intervals converts each condition into a pure inner-phase inequality

`θ_v−θ_u ≥ γ_u+γ_v + d(i,j)δ − P[w(i,j)+e(u,i)+1−e(v,j)].`

For a fixed u,v, retain the pair (d,k) minimizing k then maximizing d, since 0≤dδ≤6P/7<P. There are exactly 25 necessary inequalities, with the five self-pairs retained (they are pure radius/gap constraints). These are also sufficient for the outer insertion together with 7δ≤P, by the construction above.

The atlas patterns for shapes 14 and 17 use precisely the same ordinary host slots [0,2,3,5]. Write their inner order H,C,A,B,D, where A,B are the adjacent-slot mediums, and C,D are the two other mediums. The H pseudo-slot is −1, and e(u,i)=1[i≤slot(u)]. The resulting (d,k) table, rows and columns H,C,A,B,D, is

```text
(6,1)  (0,0)  (2,0)  (3,0)  (5,0)
(5,1)  (6,1)  (1,0)  (2,0)  (4,0)
(3,1)  (4,1)  (6,1)  (0,0)  (2,0)
(2,1)  (3,1)  (5,1)  (6,1)  (1,0)
(0,1)  (1,1)  (3,1)  (4,1)  (6,1)
```

In particular the direct B→A bound contributes γ_A+γ_B+5δ−P. The four directed paths B→H→A, B→H→C→A, B→D→H→A, B→D→H→C→A also bound θ_A−θ_B below. Maximizing these four lower bounds gives

`γ_A+γ_B + 2γ_H + 2δ + max(δ,2γ_C) + max(δ,2γ_D) − P.`

This exact simplification follows by independently choosing whether the path uses C or D; each choice replaces a δ contribution by twice the corresponding outer buffer. Thus both direct and through-H paths imply θ_B−θ_A ≤ P−γ_A−γ_B−K, where

`K=max(5δ, 2γ_H+2δ+max(δ,2γ_C)+max(δ,2γ_D)).`

In the inherited modes the smaller low a is strictly between A and B. Write η(p,q) for the clipped nonnegative projective angular lower bound for arbitrary inner radii; the true pairs obey it (a genuinely negative Q rejects the pair outright). Then the interval θ_B−θ_A is at least both η(r_A,r_B) and η(r_A,a)+η(a,r_B). Therefore

`max(η(r_A,r_B), η(r_A,a)+η(a,r_B)) + γ_A+γ_B+K ≤ P.`

This is a single coupled necessary inequality for all four residual modes, independent of the seam placement of b. For a≤1200 and r_A,r_B≥2926 in thousandths, the derivative of Q(a,x) with respect to a is (a²−x²+4,000,000)/(2a²x)<0; clipping preserves nonincrease, so η(a,x) is nondecreasing in a. With measured actual x,y this gives an exact single-parameter upper contraction for a. It can be combined with a²+b²≥4,000,000 for a lower bound on b, without asserting this already closes a whole box. When applying the contraction on a radius box, all coefficient and angular endpoint bounds must be rigorously enclosed; this note does not claim those further computations were performed.
