# A109385 global-route subcase: the exact maximum with a small rank ceiling

Dot + GPT-6.2 Sol(max), 2026-12-28. A mathematical reduction plus exhaustive integer checks of the bounded dimension kernel. No Lean or official stock verdict for this separate subcase. These results do not assert Knuth's unrestricted maximum and are not a claim about priority.

Let M_b(n) be the largest prime-subcube count among arbitrary truth sets F contained in the ranks 0 through b of the n-cube. In particular F need not be symmetric. Write M_b=0 for b<0. The exact results directly certified here are:
- M_0(n)=1 for n≥0; M_1(n)=n for n≥1.
- M_2(n)=2 binom(n,2) for n≥2.
- M_3(n)=3 binom(n,3)+1 for n≥5.
- M_4(n)=6 binom(n,4)+1 for n≥6.
- M_5(n)=10 binom(n,5)+n for n≥9.

The last bounds isolate and solve global tail components rather than moving a few entries near a single maximizer. For example, if an arbitrary truth function agrees with a central full run whose separating false layers are fixed and has only tails of cap ≤5, the tails can be replaced by explicit symmetric tails optimally (after reflecting the upper tail). Across a missing layer no cube can stretch because a cube realizes every intermediate rank. The central band without fixed separators remains the main open barrier.

## Exact charging reduction

Set a=ceil(b/2) and W=binom(b,a). For each b-support T (a subset of the n coordinates with |T|=b), restrict F to the Boolean cube [empty,T]. Let p_r(T) be its local number of primes whose upper support has size r. A globally prime [C,E] with E⊆T remains locally prime, since any strictly larger local cube is also globally true. A globally prime cube with upper rank r appears in exactly binom(n−r,b−r) such restrictions. Therefore the number of globally prime cubes with upper rank at least a−1 is bounded by
  sum_{|T|=b} ( p_b(T) + sum_{r=a-1}^{b-1} p_r(T)/binom(n−r,b−r) ).
All original primes with upper rank ≤a−2 remain prime after restricting globally to ranks ≤a−2, so their total is ≤M_{a−2}(n).

Consequently the finite condition, for **every** Boolean function H on b variables,
  p_b(H) + sum_{r=a-1}^{b-1} p_r(H)/binom(n−r,b−r) ≤ W,                   (LC)
proves M_b(n) ≤ binom(n,b)W + M_{a−2}(n). Equality is attained by the full symmetric run [a,b] and an optimal lower tail separated by the false rank a−1. The two parts have no spanning subcubes and the main run contributes exactly binom(n,b)W. All denominators in (LC) are nondecreasing in n for fixed b,r; thus it suffices to establish (LC) at the smallest claimed n.

The direct catalog uses the empty point and all b-coordinate ternary faces. A face is true exactly when its vertex mask is contained in H. It is maximal exactly when no immediate one-coordinate relaxation is true. Counts are partitioned by upper-rank index. For b=1,2,3,4 the catalog tests all 4,16,256,65,536 truth tables, respectively, using exact integer cross multiplication. It gives (LC) at n=1,2,5,6 respectively (and detects concrete counterexamples below the last two thresholds). The formula for b=0 needs no test.

## Exact 5-dimensional certificate without any literature short-cut

For b=5, let U be the upward-closed family of lower supports A such that [A,T] is all true. Equivalently U consists of every vertex whose entire upward cone is true. For a fixed U, every vertex of U must be true, every maximal outside-U support must be false, and every remaining vertex can be arbitrary: any outside-U vertex lies below a maximal forbidden vertex, so cannot become an upward-cone anchor. Thus the optional choices describe **all** truth sets with that exact U, without overlap or assumptions. The number of top-anchored primes is exactly m=|min(U)|. There are exactly 7,581 up-sets from the inclusive two-cofactor recursion; all were enumerated.

For each proper upper support E⊂T of size r≥2, compute the maximum possible number of local primes with upper E **whose lower support is not in U**. Members of U cannot be lower supports of a global prime with upper E, because they extend all the way to T. The local maximum is computed over all permitted truth subsets of [empty,E] (r≤4), and the fixed-in-U and allowable-input masks are memoized; ignoring overlap between different E only enlarges the upper bound. The weighted sum of these independent bounds plus m suffices for 7,556 up-sets at n=9. For the remaining 25, enumerate every optional truth table and directly recompute all ternary primes and the integer inequality. Exactly 66,560 truth tables were checked, zero violations. The replay did not require the known unrestricted maximum on five variables; the generic constant 243 is the total number of ternary faces and triggered zero skips. For n≥10 all 7,581 pass from the independent local upper bounds, but monotonicity already suffices.

A caution for attempts at a general proof: at b=5,n=8, local (LC) is false. The exact 32-bit truth mask 4276742526 (upward-core mask 4276676608) has upper-rank histogram [0,2,6,0,3,9], for which the weighted residual is 21/20 and the deficit from ten upper anchors is only one. This refutes the pointwise certificate, not the global rank-cap inequality in n=8, and not Knuth's conjecture. The two largest ambient conditions (n≥9 for b5, and n≥6 for b4) cannot simply be lowered by ignoring such examples.

## Remaining gap and next route

Pointwise upper-anchor inequalities cannot hold uniformly when b is too near n, because even symmetric profiles can move their highest dense run well below b. An exact extension toward central bands must use compatibility between local b-cubes and their common (b−1)-faces or control the distribution of weighted overflows rather than require every local table to pass. The map H↦U with a fixed false boundary antichain provides a compressed state space for that compatibility. The full-conjecture evidence still does not validate a global compression theorem.
