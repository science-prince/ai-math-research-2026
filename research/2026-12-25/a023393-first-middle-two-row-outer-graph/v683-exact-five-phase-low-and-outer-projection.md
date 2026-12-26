# V683: exact five-phase projection for residual chart shapes 14 and 17

**Scope.** Fix the seven inner radii (in the inherited rails) and the seven equal outer radii R=5013, and consider either residual shape 14 or 17 with either of its two seam placements for the larger low. We eliminate all nine non-high/medium phases. This gives an exact fixed-radii feasibility criterion for the closed associated chart, not a certificate that any remaining radial box is infeasible. No computation of a frontier or Lean pass is claimed here.

Let P=π. Order the five high/medium phases as H,C,A,B,D, with H at zero. In shape 14 these labels have ranks (6,4,2,3,5), and in shape 17 they have ranks (6,4,3,2,5). Four ordinary outer gaps host C,A,B,D in slots (0,2,3,5). Low a lies between A,B, and low b lies either between H,C (seam offset 0) or after D (offset 4). Both low radii are below R−2000 (in thousandths). Consequently both low-to-outer sets of actual distance constraints are automatic. This is why the two eliminated subsystems are independent conditional on the high/medium phases.

For positive radii r,s the full antipodal distance condition is equivalent to cos of the projective angle being at most Q=(r²+s²−4,000,000)/(2rs). If Q<0 the pair is impossible; reject that radius tuple. At Q≥0 write η(r,s)=acos(min(1,Q)). The ordinary difference between an ordered pair's coordinates in [0,P] must then lie in [η,P−η]. This includes the zero-separation case Q≥1. Check Q≥0 for all inner pairs before using the angular criterion. For outer pairs and all pairs with an outer radius, Q≥0 follows immediately from R²>4,000,000.

The V677 outer-phase projection already expresses existence of all seven outer phases as 7δ≤P and 25 high-to-high directed angle inequalities, one per ordered pair of the high/medium labels (including loops). The outer tableau depends on the known chart ranks, not on the values of the inner phases. Given those high/medium phases and the radius data, their feasible outer placement is reconstructed by the circular longest-path max in V677.

Now eliminate the two low phases. For each low x∈{a,b}, and each high/medium u, let e(u,x)=1 if u occurs after x in the stated chart (weak ordering is allowed). Put

`L_{u,x}=θ_u+η(r_u,r_x)−P e(u,x)`,
`U_{u,x}=θ_u−η(r_u,r_x)+P(1−e(u,x))`.

The low coordinate is in I_x=[L_x,U_x], with L_x=max_u L_{u,x} and U_x=min_u U_{u,x}. The anchor H enforces [0,P] automatically. For a the address vector e in H,C,A,B,D order is (0,0,0,1,1); for b in seam offset 0 it is (0,1,1,1,1) and for seam offset 4 it is (0,0,0,0,0). These cases include weak ties irrespective of which representative chart is used.

Let x_- be the earlier low and x_+ the later. Thus (x_-,x_+)=(b,a) at offset 0 and (a,b) at offset 4. Write λ=η(r_a,r_b)∈[0,P/2]. The two feasible low coordinates exist if and only if both I_x are nonempty and

`L_{x_-}+λ≤U_{x_+},    L_{x_+}+λ−P≤U_{x_-}.`

Necessity follows by the low pair angular bounds. For sufficiency, possible differences between the later and earlier intervals form [L_{x_+}−U_{x_-}, U_{x_+}−L_{x_-}]. Both intervals are nonempty, and the two displayed inequalities exactly guarantee overlap of that difference interval with [λ,P−λ]. Choose d in the overlap. Then choose the earlier coordinate in I_{x_-}∩(I_{x_+}−d), a nonempty interval by the choice of d; add d to obtain the later coordinate. This constructive step also gives their required weak order and pair separation.

Set c(x,x)=0, c(x_-,x_+)=λ, c(x_+,x_-)=λ−P. By replacing a max lower/min upper pair by all constituent pairs, the four inequalities L_x+c(x,y)≤U_y expand to

`θ_v−θ_u ≥ η(r_u,r_x)+η(r_v,r_y)+c(x,y)−P(e(u,x)+1−e(v,y))`

for every high/medium u,v and low x,y. This gives four possibly parallel alternatives per directed pair (including loops); all weights are positive sums of at most three angular quantities minus an integer number of half-turns. The exact reconstruction above proves that the projection added no spurious feasibility for the closed chart.

Combine these four low classes with the V677 outer class and the direct high/medium ordered pair bounds. They depend only on five high/medium phases. A radius tuple in this chart is feasible exactly when its radial sign requirements hold and this 5-node weighted directed graph has no positive cycle. A directed edge u→v is the bound θ_v≥θ_u+w. Necessity telescopes. For sufficiency, append a source with zero edges to every node, take the maximum path weight to each node, and remove any nonpositive repeated subcycle to see these maxima are attained by simple paths. Extending a path by one edge proves the corresponding edge inequality. Subtract the phase at H from all phases; the direct ordering and H bounds put them in [0,P] with H at zero. Then independently reconstruct the outer and low phases by the two prior procedures. Because low-to-outer pairs were automatic, the reconstructed entire configuration has all pair separations.

This exact phase-elimination argument can shorten certificate recipes: only five nodes remain and the formulas for shapes 14 and 17 differ by swapping the radii of A,B. It does not eliminate any of the remaining radius tuples without a further exact angular inequality, and it does not itself show the original radius-six obstruction.
