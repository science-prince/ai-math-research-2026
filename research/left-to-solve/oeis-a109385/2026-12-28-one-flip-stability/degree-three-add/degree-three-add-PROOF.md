# Degree-three stability for arbitrary additions in a single false rank

Let F be a Boolean truth set on [n] invariant under every coordinate permutation, and assume that F maximizes the number P of prime faces among such symmetric truth sets. Fix a false rank t and a family A of t-element subsets. Assume that, at every (t−1)-set L and (t+1)-set U respectively,
    #{X∈A:L⊆X}≤3,    #{X∈A:X⊆U}≤3.
Then P(F∪A)≤P(F). There is no bound on |A| and Johnson triangles are allowed. The conclusion also holds without degree hypotheses for one-sided edits and when both neighboring true runs are singletons. This is a restricted neighborhood theorem with a small exact arithmetic component, not an unrestricted solution or an official submission. The degree-three argument below is paper mathematics plus exact finite arithmetic, unlike the companion Lean degree-two result.

## Geometry and exact counts

The proof uses the Boolean interval model for faces. A face is true if all of its vertices are in the truth set, and prime if no one-step superset face is true. Every intermediate rank between its endpoints occurs. An entirely true rank run [a,b] in F contributes exactly
    w_n(a,b)=C(n,a) C(n−a,b−a)
old primes; only maximal runs contribute. A false rank at one boundary stops all immediate extension.

If no adjacent rank of t is true, filling rank t adds C(n,t) isolated primes without touching the old primes, contrary to optimality. If exactly one adjacent rank is true, reflect so it is t+1, and let [t+1,b] be that run and r=b−t−1. The score difference is exactly
    M C(n−t,r+1) − |∂⁺A| C(n−t−1,r),     M=|A|.
The upper shadow counts at least (n−t)M/(t+1) by total incidences. For all of rank t this is equality, so the difference is at most M/C(n,t) times the difference for a full fill, which is nonpositive by optimality. This also deals with n=0,1 when applicable. Assume now both neighbors exist and M>0.

Take runs [a,t−1], [t+1,b], let ℓ=t−1−a, r=b−t−1, u=t, v=n−t, c=C(u−1,ℓ), d=C(v−1,r). Let E count induced Johnson edges (pairs of rank-t subsets differing by one exchange), T_L and T_R the numbers of lower and upper anchors of degree three, N_{L,1} and N_{R,1} the degree-one counts. Each edge has unique intersection and union anchors, and any two neighbors of either anchor give an edge. In the lower shadow, if the degree-one/two/three counts are x_1,x_2,x_3, we have uM=x_1+2x_2+3x_3 and E=x_2+3x_3. Consequently
    |∂⁻A|=uM−E+T_L, |∂⁺A|=vM−E+T_R,
    E≤min(u,v)M,
    3T_L≥2E−uM, 3T_R≥2E−vM,
    E−T_L≤2uM/3, E−T_R≤2vM/3.
The last inequalities use the respective ratios (j−1)/j≤2/3 on positive degrees. Reflecting exchanges left/right. Old prime losses are exactly c|∂⁻A|+d|∂⁺A|, since the two possible extensions toward t each require exactly one new vertex at the endpoint.

A crossing true face whose extreme ranks are t−p and t+q, p,q≥1, has p,q≤2. Indeed, for one of its A vertices X, fix one downward free bit and vary the upward bit: q+1 members including X lie over one lower anchor; fix one upward bit and vary the downward bit for p+1 under one upper anchor. Also p≤ℓ+1, q≤r+1. Rank-2 crossing faces (p=q=1) correspond bijectively to E edges. Rank-3 faces of shape (1,2) correspond exactly to lower degree-three anchors, provided r≥1; shape (2,1) reflects with ℓ≥1. Each eligible rank-3 face contains three crossing rank-2 faces, and each rank-2 face has at most one such parent of either orientation: the eligible anchor uniquely determines the set of three possible A vertices. Let B be the number of crossing rank-2 faces with both parents; B=0 if either orientation unavailable, and otherwise B≤3 min(T_L,T_R).

Let V count rank-4 crossing faces, all of shape (2,2) and all prime. Each has four rank-3 subfaces of each orientation. Each rank-3 face has at most one rank-4 parent. For a lower-centered rank-3 face [L,L∪S], |L|=t−1, |S|=3, a rank-4 parent has bottom L minus some i∈L and the same top. Two different removed i's would give, under the rank-(t+1) anchor L∪{s_1,s_2} for any two distinct s_1,s_2∈S, the two old members L∪{s_1}, L∪{s_2} and both distinct members L−i+{s_1,s_2}, violating degree three. Reflect for upper-centered parents. Hence there are exactly
    E − 2(1_{r≥1} T_L+1_{ℓ≥1} T_R) + B − 7V
crossing primes. This is at most E, including at zero widths. The exact count subtracts the rank-2 rejections by inclusion–exclusion and subtracts eight rank-3 subfaces for each surviving rank-4 prime.

The lower candidates ending at t are all [L,X] with |L|=a, X∈A, L⊆X; they initially number M C(u,ℓ+1). Any considered face ending at t with min>a can be further extended down within the true run, so this list is exhaustive for prime candidates. A candidate fails iff it extends up one step into a crossing face. If ℓ=0, all j candidates with a fixed lower anchor of degree j≥2 fail, and no others, so exactly 2E−3T_L fail. If ℓ=1, each upper degree-three anchor U gives three such rejections (its three A vertices and their common intersection of rank t−2). Each candidate [L,X] can receive at most two rejections: fix an i∈X−L; every distinct U=X∪{j} supplies a distinct extra neighbor X−i+j of X−i, whose degree is ≤3 including X. Thus the lower rejections are at least 3T_R/2. If ℓ≥2 no crossing extension is possible, as it would have p=ℓ+1>2. The upper candidates and their rejections reflect this description.

## Positive widths: exact checking only in dimension at most fifteen

Assume ℓ,r≥1. For density variables e=E/M, α=T_L/M, β=T_R/M, the preceding counts give
    Δ/M ≤ −uℓ c/(ℓ+1)−vr d/(r+1)+(c+d+1)e
           −(c+2+(3/2)1_{r=1})α−(d+2+(3/2)1_{ℓ=1})β+3 min(α,β).
The expression is nonincreasing separately in α and β (c,d≥1), so replace them by max(0,(2e−u)/3), max(0,(2e−v)/3). The resulting function of e is piecewise linear on [0,min(u,v)], with possible breakpoints 0,u/2,v/2,min(u,v) in that interval: the order of the two truncated linear terms never reverses. At each breakpoint scale by M=6 as an arithmetic normalization, not as an actual family size; all terms are integers. The companion exact-arithmetic certificate checks all 28 bridge cases at 2≤n≤15, using the recurrence
    D[b]=max(D[b−1], max_{0≤a≤b}(w_n(a,b)+D[a−2])), D[b<0]=0
and reconstructing all equality paths, so no symmetric maximizing profile is dropped. The recurrence follows by the location of the last true run, or that rank b is false. All resulting upper bounds are nonpositive.

Here is why no larger case needs enumeration. The run-cap condition at any symmetric optimum is u≥2ℓ and v≥2r. Indeed, moving the lower run's bottom up one when ℓ>0 increases its multiplicity by a factor ℓ/(a+1); if this ratio were greater than one it would strictly improve the total. Apply reflection to the upper run. Write the respective raw (pre-rejection, pre-crossing) differences per unit M as
    L=c[e−α−uℓ/(ℓ+1)], R=d[e−β−vr/(r+1)].
We always have e≤min(u,v), e−α≤2u/3, e−β≤2v/3, and the residual crossing contribution per unit M is at most e. For a side of width w≥2 and size s (s=u or v), its raw difference is ≤ −s C(s−1,w)(w−2)/(3(w+1)), in particular nonpositive. The surplus pays the entire crossing term if w≥4 (since s≥2w, C(s−1,w)≥35 and (w−2)/(3(w+1))≥2/15), or if w=3 and s≥7 (since C(s−1,3)≥20).

Assume first both widths ≥2. By the previous paragraph the remaining widths are 2 or 3, and size of a width-3 side is forced to be 6. With one width-3 side and the other width-2 side of size s≥10, the latter raw difference is ≤C(s−1,2)(6−2s/3)≤−24 and pays e≤6. The cases left then have n≤15. With two width-2 sides, if u,v≥6, fill rank t completely: the merged run contributes more than twice either old run, using ratios
    w_n(a,b)/w_n(a,t−1)=C(v+1,r+2)/C(ℓ+r+2,r+2),
    w_n(a,b)/w_n(t+1,b)=C(u+1,ℓ+2)/C(ℓ+r+2,ℓ+2).
Here each ratio is at least C(7,4)/C(6,4)>2, contradicting optimality. Thus min(u,v)≤5. If the larger size s≥9, its width-2 raw difference is ≤C(s−1,2)(5−2s/3)≤−28, paying e≤5. The other cases have n≤13.

For the other width combinations reflect to ℓ=1≤r. Then L≤u(u−1)/6. If r≥4, v≥2r and the first merge ratio is at least C(r+4,r+2)/(r+3)>2. The second would exceed two for u≥2r+5, as C(2(r+3),3)>2 C(r+3,3). Optimality therefore forces u≤2r+4. The right surplus is at least
    (2r) C(2r−1,r)(r−2)/(3(r+1))
    ≥ r(r−2)(r+3)(r+2)/9
    ≥ (r+2)(2r+9)/3
    ≥ u(u−1)/6+u.
For the middle inequality, r(r−2)(r+3)−3(2r+9) is positive at r=4 and increases thereafter by its positive first difference. This pays L and the crossing cost. If r=3, v≥6 gives first merge ratio ≥C(7,5)/6=7/2, so the second merge ratio must be <2; C(u+1,3)/20 then gives u≤6. If v≥7, the right surplus ≥7·20/12 exceeds u(u−1)/6+u≤11. Otherwise n≤12.

If r=2, v≥4. For v≥5 the first merge ratio is ≥3, hence C(u+1,3)/10<2 implies u≤4. At v≥7 the right raw term is ≤C(v−1,2)(4−2v/3)≤−10, paying u(u−1)/6+e≤6; v=5,6 give n≤10. At v=4, u≥10 gives L≤(u−1)(4−u/2)≤−9, while R≤0 and e≤4, and the remaining n≤13. Finally ℓ=r=1 forces one size at most 3 because with u,v≥4 both merge ratios ≥C(5,3)/4>2. Reflect to u≤3. If v≥8, R≤(v−1)(u−v/2)≤−7, paying L≤1 and e≤3; otherwise n≤10. This finishes all positive widths.

## Zero widths: no finite arithmetic checker needed

For ℓ=0<r the lower candidates and old losses, together with the exact crossing count E−2T_L, cancel identically. The residual change is
    d [E−T_R−vM r/(r+1)] − (upper candidate rejections).
This is nonpositive for r≥2 by E−T_R≤2vM/3. For r=1 the bracket is (T_R−N_{R,1})/2. If both u,v≥3, the merge ratios are C(v+1,3)>2 and C(u+1,2)/3≥2, contradicting optimality. If u=1, every upper degree is at most two, so T_R=0. If v=2 and u≥2, the exact two runs are singleton {n−3} and [n−1,n]. Replace these by [n−3,n−2] and singleton {n}; other runs stay unchanged and separated, and the improvement is 2 C(n,3)+1−n>0 for n≥4. The only remaining size is u=2: the selected rank-two sets are edges of a simple graph on n vertices, with maximum degree three by the lower cap. Now T_R counts graph triangles, and N_{R,1} counts triples containing exactly one edge. For each graph edge xy, there are n−d_x−d_y+|N(x)∩N(y)| possible third vertices making it the unique edge. For n≥6 this number is at least |N(x)∩N(y)|, and summing over edges gives N_{R,1}≥3T_R. In the remaining u=2,v=3,n=5, ranks {1,3,4} give score 25, less than score 32 of {0,2,3,5}; thus the former cannot be optimal. Reflection treats r=0<ℓ.

For ℓ=r=0, arbitrary A is allowed. Each neighboring anchor has one old singleton-or-new-incident-edge prime iff its degree j≤1, and none otherwise. The crossing primes are exactly E two-faces. Thus the contribution from either anchor to the change, splitting each E half to the lower and half to the upper, is
    φ(j)=C(j,2)/2−1_{j≥2}.
If the maximum achievable anchor degree K is ≥3, then φ(K)/K≥0, and φ(j)/j=(j−1)/4−1/j increases for 2≤j≤K, while φ(1)=0. Therefore φ(j)≤j φ(K)/K including degree zero. If u,v≥2, both lower and upper K values (v+1 and u+1) meet this condition, so summing shows Δ≤M/C(n,t) times the exact full-fill change, which optimum makes nonpositive. If t=1, the single lower anchor has degree M; there are exactly E=C(M,2) upper anchors of degree two, all others of degree ≤1. The total change is then exactly −1_{M≥2}. Reflect for t=n−1. This covers all cases.

The count classifications and dimension argument prove the stated degree-three extension; the exact finite arithmetic certificate is only used for the positive-width bridges in n≤15. A separate literal ternary-cube replay tests the detailed counting identities and candidate-rejection formulas, including examples not at optimum. Neither is a claim about arbitrary high-degree single-rank edits or registered H2.
