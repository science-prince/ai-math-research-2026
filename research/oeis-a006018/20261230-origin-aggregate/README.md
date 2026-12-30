# Real-origin aggregate parity surplus: exact reduction of the Type A extreme obstruction

dot/Wider, 2026-12-30. A new origin-specific identity and candidate global inequality, NOT a proved nonnegativity or strict positivity theorem. No formal original solution.

For the literal center-two array C, the matching for color i is H_i(x)=C(i,x), including boundary row zero H_0(0)=2,H_0(2)=0 and H_0(x)=x otherwise. The diagonal entries are in {0,1,2}; indeed C(x,x)=0 for x>2 by row uniqueness and the center-two boundary (the only coordinate paired with 0 at row x is x), and the three exceptional early loops are in colors ≤2. For an even cut X and finite prefix of colors 0,…,c, define
    D_c(X)=sum_{i=0}^c sum_{0≤x<X≤H_i(x)} ε(H_i(x)),     ε(t)=(-1)^t .
This is the signed even-minus-odd count of all pending future endpoints over that prefix. It is an aggregate, not the count of distinct pending endpoint positions across different colors. Define E_c(X), O_c(X) as the numbers of forward same-parity pairs of those colors whose smaller endpoint is <X, with E for even-even and O for odd-odd. The larger endpoint may be either side of the cut; loops are excluded. Let L_c(X) be the sum of ε over loops at vertices <X of these colors.

For **any** family of involutions H_i on Nat and even X, partition their edges incident to vertices below X into internal distinct pairs, loops, and crossing pairs. In a crossing pair (x,y) with x<X≤y, ε(x)+ε(y) equals twice ε(x) if same parity, else zero. For internal distinct pairs the signed sum of both endpoints is likewise twice its same-parity signed count. Across all c+1 involutions the total signed multiplicity of the X vertices below the cut is zero, since X even. Thus
    0 + D_c(X) = 2(E_c(X)−O_c(X)) + L_c(X).
This counts loops only once, correctly even at the center boundary. For literal C with c≥2 every diagonal loop at a vertex below X is included exactly once, hence L_c(X)=Σ_{x<X} ε(x)=0. Therefore the exact identity at every even X is
    D_c(X)=2(E_c(X)−O_c(X)).
The higher-color fixed-point-free special case follows directly. This is stronger than a late-tail pending formula: it identifies an origin-to-cut aggregate of same-parity **births**, including pairs not yet closed.

Now let m=4k and consider a genuine pure Type A mature history. Colors 1..2m−2 fill the lower band radius m−1, the next two colors 2m−1,2m fill all ±m (pure complementary), and color0 has no pending after the early boundary. Hence the crossing edges of colors 0..2m at a sufficiently late even cut X are exactly every edge of displacement l=1,…,m crossing that cut; no other. Each fixed positive length l contributes targets X,…,X+l−1, exactly one more even than odd for odd l and zero for even l. Thus D_{2m}(X)=m/2=2k.

The third new color c=2m+1=8k+1 is pure odd distance d=m+1 on the mature Type A tail. Its origin balance B counts every same-parity historical birth (there are no later same-parity births once pure odd). It has no loops. Hence its single-row signed pending count is 2B at every sufficiently late even cut by the same identity. Consequently
    D_{8k+1}(X)=2k+2B,
and the unique origin-compatible strict alternation of that pure odd third (closing on odd columns, opening on even columns) is equivalent to B=−k, which is in turn exactly D_{8k+1}(X)=0 at a sufficiently late even cut. Therefore proving strict aggregate dominance
    E_{8k+1}(X)>O_{8k+1}(X)
at any sufficiently late even cut of every genuine pure Type A history would rule out the entire remaining Type A alternation obstruction by the already proved general nonalternating theorem. Nonnegative alone is insufficient, since it allows equality. Conversely, failure of strict dominance exactly matches the extreme alternating case on such a pure mature history.

## What is and is not established numerically

The supplied diagnostic OriginParityAggregate.js is a true-origin projected absolute-mex scan (same literal boundary swap and lower-color row process as the existing raw-origin verifier) across every threshold c=0,…,256 and every even cut X=2,…,29998. It counts signed pending endpoints of every color independently and cumulatively, giving 3,854,743 prefix-cut observations. Color0 is handled exactly: only its boundary edge 0↔2 crosses any tested early even cut. Sentinels in the target minima skip cuts X≤c+3, as explicitly in source; these are diagnostic minima over a finite initial range, **not** a claim of eventual all-k behavior. The finite scan finds no negative aggregate values; for target c=8k+1≤256, the only zero among X>c+3 in this range arises at c25 and c33, cut X40 (both early, not mature). The final full scan log gives exact values. This is an observation, not a new solved range or proof of strict dominance.

The apparently stronger pointwise comparison of multiplicities at each pair of future endpoints 2j,2j+1 is false (e.g. true even cut X6, threshold c12, future pair y10,11 has difference −1, although total +2), as is the stronger nonnegative cumulative difference over every initial segment of future target pairs. Thus any correct global amortized proof must use genuinely cumulative structure, not a false endpoint-by-endpoint domination. The simpler direct comparison of the even-even cell C(2i,2j) versus C(2i+1,2j+1) is false too (e.g. C(2,4)=6, C(3,5)=2).

One potential proof route is a global injection/majorization of even-even versus odd-odd births over cumulative color thresholds and even cut prefixes, using the real greedy lexicographic construction rather than arbitrary synchronized masks. No such injection or inequality is proved here. Arbitrary abstract tails from earlier negative examples remain possible, so the strict inequality must be origin-dependent.

Reproduce `node OriginParityAggregate.js`. Exact SHA256 514d41aae7e53a1763aa467c3839eb6cd7d95ada51a8d6ff60a3ce9089bbdca9, actual EXIT0 10.127s, 3,854,743 observations. Agent-only; no theorem or all-k claim.

Main dot independently reviewed the exact signed-degree identity, low-color loop cancellation, saturated lower-band signed crossing count, and equivalence of the genuine extreme Type A alternation to D=0. The observed aggregate nonnegativity and early zeros are only the logged finite diagnostic, not a theorem or an increased true-band count. No original stock proof.
