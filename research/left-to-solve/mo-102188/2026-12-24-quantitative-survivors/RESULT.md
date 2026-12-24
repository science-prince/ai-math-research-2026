# Quantitative survivor means and the all-miss extreme
## MathOverflow 102188, original queue #54

Let C_N be the survivor count after N independent uniform births on [0,1], with one independent uniform service at each row i=2,…,N. At its row, the service removes the least live birth strictly larger than its height, if such a birth exists. Use natural logarithms. We prove

    liminf E C_N / sqrt(N log N) >= 1/sqrt(pi log 4) = 0.4791785128… ,
    E C_N = O(sqrt(N) log N).

This makes the previously unquantified divergence E C_N/sqrt(N) quantitative. The two orders do not match; neither an exact mean asymptotic nor a claimed literature priority is implied. A separate exact generating function for p_N = Pr(C_N=N) shows

    lim (log p_N)/N = -log 4,
    log(sum_{k=1}^N 4^(k-1) p_k) ~ 3 (pi^2/4)^(1/3) N^(1/3),

and the latter constant is the limsup of log(4^(N-1)p_N)/N^(1/3), not a proved pointwise limit. The exact small-N distribution through N=10 is independently replayable.

Provenance: the cached queue and prior CLT.md/FUNCTIONAL.md for MO 102188 already establish the Hall/Poisson representation, unquantified divergence in the Poisson model, and the original centered Gaussian and functional limits. The prior Hall and fluctuation directions credit Trey Beathard and other original contributors. We use those same objects, not claim any original or official result is new. We do not re-prove the centered CLT. The constructions, expectation-scale transfer, explicit rate bounds and extreme-event calculation below are distinct from that archived packet. Lean checks the finite rank model, local geometry/scale arithmetic and ODE algebra, not the probability/analysis theorems end to end. Official status not fetched or represented; no submission.

## 1. The score representation

Each service can be paired with a birth at its row or an earlier row if its height is smaller than the birth height. All heights are distinct a.s. Greedy least-feasible matching is maximum: keep the already-fixed service choices and consider the next service. If a maximum completion gives it a larger birth rather than the greedy birth, move the greedy birth here, transferring that larger birth to the later service previously using the greedy birth, if any. Such transfer is permitted by both the order and height. If the service was unused, move the greedy birth here from its later match or augment. If no live birth qualifies, this service cannot be used in a completion with the earlier choices fixed. Thus Hall deficiency is the number of survivors.

Write D(h) for the number of births at heights at most h(i/N) minus the number of services at such heights, for nondecreasing h:[0,1]→[0,1]. Every neighbor of the births counted by h is among the counted services. Conversely for any chosen births use h(i/N) equal to their running largest height through row i (zero if empty); counted services then coincide with their neighbors, and counted births may include additional births. It follows that C_N=max_h D(h) a.s.

Let F(lambda) denote the expected maximum of this signed score in a unit square with independent Poisson positive and negative clouds, intensity lambda each, both now with random times. Any rectangle gives F(lambda*area) by coordinate rescaling. There are finitely many distinct scores on each realization, measurable by sorting its heights and times. Both conventions ignore zero-probability boundary coincidences of deterministic grid lines.

## 2. Independent middle-square lookahead

In [0,1]^2 place p+=(1/2-h,1/2+h) and p-=(1/2+h,1/2-h), 0<h≤1/2. A monotone upper threshold through p+ includes all points in the open middle square M=(1/2-h,1/2+h)^2, while a threshold through p- excludes them. Inspect only the signed score S(M) there, choosing p+ when it is nonnegative and p- otherwise. After the choice, the below-left and above-right child rectangles for this pivot each have area q=1/4-h^2. Inside those rectangles independently maximize over monotone thresholds, scaled into their bounds; outside the two children the remaining counted region is the lower-right rectangle forced by the pivot, containing M precisely on the plus branch. Children and the remaining counted region after removing M have independent Poisson restrictions conditional on the choice, exactly because M is outside all four prospective child interiors. The latter region has conditional mean signed score zero. For h=1/2 there are no children and the rule is just all or nothing. Thus with G(s)=E[(P_s-Q_s)_+] for independent Poisson(s) variables,

    F(lambda) >= 2 F(q lambda) + G(4 h^2 lambda).

This comparison is valid without assuming an optimizer for any continuum of boundary values; the greedy finite possible score in the chosen rectangles can be joined by vertical jumps at the pivot times. The interior inclusion at the center depends only on monotonicity and the selected pivot. Additivity of Poisson over disjoint sets therefore applies at every chosen stage. Moreover G(s)/sqrt(s)→1/sqrt(pi), by the Poisson CLT for (P_s-Q_s)/sqrt(2s) and its bounded second moment 1.

Use L complete levels, taking 2h=1/sqrt(ell) when ell levels remain. For depth j from zero to L-1, ell=L-j and there are 2^j identical-area rectangles, each of intensity lambda_j=lambda*(L-j)/(L*4^j). Indeed q=(ell-1)/(4 ell) telescopes. The central score there has Poisson intensity s_j=lambda/(L*4^j). The constructed policy has exactly the resulting sum of expected gains,

    F(lambda) >= sum_{j=0}^{L-1} 2^j G(lambda/(L*4^j))
               = sqrt(lambda/L) sum_{j=0}^{L-1} G(s_j)/sqrt(s_j).

For example take L=floor(log_4 lambda - 2 log_4 log lambda) for all sufficiently large lambda. Then L~log lambda/log 4, and min_j s_j→infinity. Uniform use of the scalar limit proves the displayed liminf for F. The key point is that the gain at a level is of first order in h but the proportional loss in available square-root area is only of second order. Counting the nested supports as if always disjoint across both possible pivots would be incorrect; only disjointness from the inspected square and within the selected branch is used.

## 3. An upper comparison

Let m=2^j and quantize an arbitrary monotone subgraph by taking the union R_j of whole dyadic m-by-m grid cells beneath its graph (in their interiors). This is a lower approximation, and the approximations are nested. The undetermined cells meet the completed graph and number at most C m: a monotone lattice staircase crosses at most 2m grid lines, apart from taking an adjacent layer of cells to handle exact grid boundaries. Each approximate graph is specified by its ordered list of m column heights, with at most binom(2m,m) possibilities. More generally the possible boundary tubes, with a fixed number k of horizontal neighbor cells, are covered by at most exp(C m) deterministic sets with area at most C(k+1)/m: follow a monotone lattice path across the square, including vertical edges at jump columns, then include its adjacent layers and k cells on each horizontal side. The initial and terminal vertical sections may be extended to the corners. This argument works for thresholds with jumps at finite or infinite sets of times because the completed monotone graph is contained in a staircase neighborhood. These coverings concern the uncertain cells, not all cells under the path.

For j≥1, a dyadic increment R_j minus R_(j-1) has area at most C/m and at most exp(C m) possible shapes (count ordered pairs of grids). Its signed Poisson MGF is exp(2 lambda |A| (cosh t-1)). For 1≤m≤sqrt(lambda), take t=m/sqrt(lambda)≤1. Jensen's inequality and exp(t max score)≤sum exp(t score) give E max score ≤ C sqrt(lambda), using cosh t-1≤C t². The area-one coarsest grid has the same bound by t=1/sqrt(lambda). At the finest dyadic m between sqrt(lambda)/2 and sqrt(lambda), bound the missed absolute score by the maximum *unsigned* count of the boundary covers, Poisson with means at most C lambda/m for each fixed cover. The MGF at t=1 and exp(C m) covers give O(sqrt(lambda)). Maximizing the telescoping sum of scores over h by the sum of maxima proves F(lambda)=O(sqrt(lambda) log lambda).

## 4. Mean-scale transfer to the fixed-row model

The usual coupling in the prior proof gives an error O_P(sqrt N). We need an error in expectation. Independently for each sign, given the Poisson count P, sort its P iid uniform times T_(j) and use iid heights in that order; couple their common prefix of length min(P,N) with row heights at times j/N. Each of O(|P-N|) deleted or inserted points changes every score by at most one, with E|P-N|≤sqrt N per sign. Remove the artificial first service at cost at most one. It remains to bound the error from moving common points.

Put m=ceil(sqrt N) and let D be the maximum displacement across the common points of both signs (zero for an empty common prefix). Conditional on P>0, the empirical CDF of the Poisson times gives

    |T_(j)-j/N| <= sup_t |F_P(t)-t| + |P-N|/N.

The Dvoretzky--Kiefer--Wolfowitz inequality conditional on P≥N/2, and the ordinary Poisson Chernoff bound, give Pr(D>k/m)≤C exp(-c k²) for integers 0≤k≤m. Indeed outside |P-N|≤kN/(2m) use the Poisson tail for deviations up to N/2, and on its complement use the empirical bound at k/(2m); union bound covers both signs and P<N/2. The discrepancy for any threshold when D≤k/m comes only from Poisson points within horizontal distance k/m of its completed graph, where one can use the unsigned count including discarded points. Let W_k be the maximum of the unsigned counts on the deterministic covers from §3, for this grid and width k+O(1). By the Poisson exponential moment with t=1 and a union bound, Pr(W_k>x)≤min(1, exp(C(k+1)m-x)). Integrating the tail yields (E W_k²)^(1/2)≤C'(k+1)m. On the event ceil(mD)=k use W_k, including k=0. No independence from D is assumed: Cauchy--Schwarz gives

    E W_ceil(mD) <= E W_0 + sum_{k=1}^m (E W_k²)^(1/2) Pr(D>(k-1)/m)^(1/2)
                 = O(m).

This also bounds the absolute difference between the expected maxima, because the difference of two suprema is bounded by the supremum of the score discrepancies. Thus |E C_N−F(N)|=O(sqrt N), and §§2–3 prove both mean assertions.

## 5. Exact rank counts

Events are determined by the relative order of the 2N-1 independent uniforms. At stage N, retain a binary string of length 2N-1 marking live births among all revealed ranks, including deleted births and service ranks as unmarked positions. Insert the next birth as a mark at any of 2N rank slots. Insert the new service at any of 2N+1 slots, deleting the first pre-existing mark strictly to its right, and keep the new service rank as unmarked. All ordered insertions are equiprobable, conditional on the previous full relative order, since all final orders are uniform. No lost information affects the rule. Induction gives exact integer counts over (2N-1)! orders, even when histogram states aggregate. Rank masks and exhaustive chronological permutations give independent full histograms through five births; a Hall subset oracle also checks all horizons through four on every permutation and a deterministic fifth-horizon sample. The polynomial and precedence-DAG recurrences below independently check the all-miss bin through ten births. For instance N=4 gives counts 1534, 2196, 1108, 202, over 5040 orders for C_4=1,2,3,4. This is not a projected limiting distribution.

## 6. The rare all-miss outcome

The event C_N=N means every service missed. Let f_n(x) dx be the joint mass of all misses and the largest birth by row n in dx. Then f_1(x)=1, and inserting the next uniform birth and checking that the service is above the new largest gives

    f_(n+1)(x)=(1-x)[x f_n(x) + integral_0^x f_n(u) du],
    p_n=integral_0^1 f_n(x) dx.

A separate integer count regards the largest-to-smallest rank order as a linear extension (in increasing order of heights) of the precedence conditions U_j<V_i for all 1≤j≤i and i≥2. Extension DP adds any label whose prerequisites are already inserted. The same condition also follows directly from no deletions: all births remain, and each service must exceed all currently present births.

For 0<z<4 put B(x)=1-z x(1-x). Let A(z,x)=sum_{n≥1} z^(n-1) integral_0^x f_n. The positive Volterra solution with A(0)=0 in the x-variable is

    B A_x = 1+z(1-x)A.
    A(z,1) = exp[(z/2) J(1)] integral_0^1 B(x)^(-1/2) exp[-(z/2) J(x)] dx,
    J(x)=integral_0^x 1/B(u) du.

Indeed z(1-x)=z/2−B'(x)/2, so the integrating factor is sqrt(B) exp[-z J/2]. The solution and its derivative are nonnegative. To justify summing inside the radius rather than assume a radius, the derivative of this solution is a nonnegative fixed point of the inhomogeneous equation f=1+z T f from the displayed density recursion. The partial sums are successive iterates from zero and are bounded above by that pointwise finite fixed point. Monotone convergence gives a bounded solution of the same Volterra equation (using its integral for continuity) and uniqueness of the first-order ODE identifies the limit.

Set r=sqrt((4-z)/z), Theta=arctan(1/r). Substitute 2x-1=r tan(theta) to obtain

    A(z,1) = exp(Theta/r)/sqrt(z) * integral_{-Theta}^{Theta} exp(-theta/r) sec(theta) dtheta.

Now theta=−Theta+r u gives as r→0+

    A(z,1) ~ [exp(-2)/2 * integral_0^infty exp(-u)/(1+u) du] exp(pi/r).

For the last limit, 2Theta/r=pi/r−2+o(1), and r sec(−Theta+r u)→1/(1+u) for fixed u; it is bounded by sqrt(1+r²) throughout the interval. Thus dominated convergence applies. In particular if a_k=4^k p_(k+1), its Laplace sum L(t)=sum_{k≥0} a_k exp(−tk)=A(4 exp(−t),1) satisfies log L(t)~pi t^(−1/2).

For completeness, this gives the claimed cumulative asymptotic without a complex singularity assumption. The upper bound for sum_{k≤n} a_k is exp(tn) L(t), with t=(pi/(2n))^(2/3). For a lower bound tilt to probability weights a_k exp(−tk)/L(t), and put m=(pi/2)t^(−3/2). For any fixed δ∈(0,1), both tails of the tilted index outside [(1−δ)m,(1+δ)m] tend to zero, by Markov bounds at ±u t for small fixed u>0. The logarithmic leading upper-tail coefficient after division by pi t^(−1/2) is (1−u)^(−1/2)−1−u(1+δ)/2, and the lower-tail coefficient is (1+u)^(−1/2)−1+u(1−δ)/2; each is negative for small u. Take m=n/(1+2δ). The sum up to n is then at least (1−o(1)) L(t) exp(t(1−δ)m). Letting δ↓0 gives log(sum_{k≤n} a_k)~3(pi²/4)^(1/3)n^(1/3). Bounding each term by the partial sum gives the upper bound on its log limsup; an eventually strictly smaller individual limsup would imply a smaller cumulative constant by bounding each of n terms, a contradiction. Finally p_N≥2^{-(2N-1)} by taking all births below 1/2 and all services above it. Together with the cumulative upper bound this yields the exact exponential rate for p_N, while leaving the pointwise stretched-exponential limit open.
