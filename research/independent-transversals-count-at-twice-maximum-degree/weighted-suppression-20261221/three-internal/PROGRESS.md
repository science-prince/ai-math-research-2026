# Independent transversals at width 2d: unconditional weighted triple suppression

**Status:** exact open proof task revisited on 2026-12-20 UTC / 2026-12-21 Beijing time. The full counting conjecture remains open. The two-internal **total** effective-mass inequality is not used or proved. This checkpoint adds a paper proof of a direct local three-internal-part replacement, valid for arbitrary weighted inputs, and independent exact regression tests.

Live task: [Left to Solve](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree). On this check it showed “Open problem: find a proof” and “No verified solution yet.” The statement is the sharp conjecture in [Cames van Batenburg–Haxell–Kang–Wdowinski, Conjecture 4](https://arxiv.org/html/2611.21966v1) and the counting form discussed by [Buys–Kang–Ozeki](https://arxiv.org/html/2407.04367v1). The new local result is not a submitted or accepted OMA solution.

## 1. Setup and statement

Fix d >= 1 and a finite collection of parts with 2d vertices each. Write each integral over a part for d^{-1} times the sum, so each part has measure 2. Let w be a symmetric interpart conflict kernel with values in [0,1]. Its normalized degree at every vertex (sum of integrals over other parts) is at most 1. Compatibility is 1-w; within-part edges do not matter. The weighted transversal count Z is the ordinary sum over choices of one vertex per part of the product of their pair compatibilities.

Let X,U,V,W,Y be five **distinct** parts on a path in the interaction graph of positive interpart weights. The respective neighbors of U,V,W in that graph are exactly {X,V}, {U,W}, {V,Y}. Other connections between the remaining parts, including X--Y, are unrestricted. For fixed x in X,y in Y set
$$
C(x,y)=\int_U\int_V\int_W
(1-w(x,u))(1-w(u,v))(1-w(v,z))(1-w(z,y)),\qquad
D(x,y)=(1-C(x,y))_+ .
$$
Here z is a vertex of W; the notation r_+ means max(r,0). The theorem is
$$
\int_Y D(x,y)\le\int_U w(x,u),\qquad
\int_X D(x,y)\le\int_W w(z,y).
\tag{1}
$$
Delete U,V,W, and change only the X,Y edge weights to w' = w+(1-w)D, with all variables evaluated on (x,y). Its increment is at most D. Thus (1) spends at most the degree released at every endpoint, so the smaller kernel is feasible. Since C >= 1-D and the removed vertices have no other neighbors, termwise comparison for each fixed configuration of remaining parts gives Z(old) >= d^3 Z(new). The d^3 converts the three normalized integrals into ordinary sums.

The row estimate will be proved with x fixed; taking the reversed path gives the column estimate (also in the presence of an existing X,Y arm). The proof below is finite averaging, not a binary-profile restriction or rounding argument.

## 2. Two-step row lemma, reproduced for self-containment

Consider two intermediate parts V,W with left input weight p(v) in [0,1], normalized mass A=integral_V p <= 1. Their mutual kernel is m(v,z) and the outgoing kernel to Y is b(z,y). All weights are feasible under the normalized cap: the m-row degree at any v is at most 1; at each z, h(z)+r(z) <= 1 where h(z)=integral_V m(v,z) and r(z)=integral_Y b(z,y); each beta(y)=integral_W b(z,y) is at most 1. Set E=integral_W h, B=integral_W r, so E+B <= 2. The conditional two-step completion is
$$
F(y)=\int_V\int_W(1-p(v))(1-m(v,z))(1-b(z,y)).
$$
Then integral_Y (1-F(y))_+ <= A.

* If E <= 1, dropping the m constraint and debiting at most E gives F >= (2-A)(2-beta)-E = 1-A beta+(1-E)+2(1-A)(1-beta). For 0 <= t <= 1, (t-(1-E))_+ <= E t. Hence (1-F)_+ <= E A beta, and integration costs at most A E B <= A, since E(2-E) <= 1.
* If E > 1, B < 1. For a fixed z, integral_V (1-p)(1-m) >= 2-A-h(z) >= 1-A+r(z). After multiplying by 1-b(z,y) and summing, the loss integral_W r(z)b(z,y) is at most min(beta,B). This gives F >= (1-A)(2-beta)+B-min(beta,B). Independently, integrating across W first gives F >= (2-A)(1-beta): the bracket loses at most 1 to m and at most beta to b. If B=0, beta=0 and there is no deficit. If 0 < B < 1 and beta <= B, the positive part of the minimum of the two resulting affine upper bounds for the deficit is convex in beta: the affine bounds have the same slope 2-A. It vanishes at 0 by the second estimate and is at most A at B by the first, so is at most A beta/B by the chord bound. For beta >= B the first estimate gives F >= 1-A, hence the same bound holds there. Integrating proves the claim.

In applying this lemma it is permitted, but not required for the proof just given, that p(v)+integral_W m(v,z) <= 1.

## 3. Fix x: one message and its two basic bounds

Let alpha = integral_U w(x,u) in [0,1], s=1-alpha, and ell=1+s=2-alpha. The message after summing U is
$$
t(v)=\int_U (1-w(x,u))(1-w(u,v)).
$$
Let k(v)=integral_W w(v,z), h(z)=integral_V w(v,z), and E=integral_V k = integral_W h, the normalized V,W mass. Two bounds used below are
$$
s+k(v)\le t(v)\le\ell,\qquad \int_V t(v)\ge\ell.\tag{2}
$$
For the pointwise lower bound, the incoming U-degree of v is at most 1-k(v), and the product in the integral loses at most alpha plus that degree. The upper bound drops the U,V constraint. For the total bound, integrate first over v for each u; integral_V(1-w(u,v)) >= 1 by u's degree cap. The subsequent V-to-W-to-Y operations have nonnegative kernels, so reducing t pointwise can only **increase** the final deficit. This will justify every replacement of that message.

## 4. Light last internal arm, E <= 1

First suppose alpha >= E. The function t-s takes values between k and 1 by (2), and its integral is at least ell-2s=alpha. Choose q with k <= q <= t-s, integral_V q=alpha by interpolation: if integral_V(t-s)=E=alpha take q=k; otherwise set q=k+theta(t-s-k) with theta=(alpha-E)/(integral_V(t-s)-E) in [0,1]. Replace t by s+q. The replacement has total ell, stays between 0 and ell, and is pointwise no larger than t.

For z in W define
$$
u(z)=\int_V q(v)w(v,z),\qquad f(z)=s h(z)+u(z),\qquad
\delta=\int_W(h(z)-u(z)),\qquad K=\int_W f(z)(1-h(z)).
$$
We have 0 <= u <= h <= 1, and also u(z) <= integral_V q = alpha because w <= 1. Thus delta,K >= 0. From f=ell h-(h-u) it follows that integral_W f=ell E-delta. The W message is ell-f(z), nonnegative and at most ell, with total
$$
T=2\ell-\int_W f=\ell(2-E)+\delta\ge 1.
$$
Write b(z,y)=w(z,y), r(z)=integral_Y b(z,y), and
$$
J(y)=\int_W (\ell-f(z))b(z,y).
$$
Because integral_W b(z,y) <= 1, 0 <= J(y) <= ell. The final completion after the message replacement is T-J(y). The chord of the positive-part function on [0,ell] gives
$$
(1-T+J(y))_+
\le\frac{(1-T+\ell)_+}{\ell}\,J(y),
$$
since T >= 1 and ell >= 1. Integrating, use r(z) <= 1-h(z) (the degree cap of z) to obtain
$$
\int_Y D(x,y)
\le(a-\delta)_+\bigl(2-E-K/\ell\bigr),\qquad
a=1-\ell(1-E).\tag{3}
$$
Here r(z) was only bounded above, not changed or assumed saturable.

The correlation between u and h yields the key debit. At each z,
$$
\begin{aligned}
\ell(1-\alpha)h-f(1-h)
 &=\ell h(h-\alpha)+(h-u)(1-h)\\
 &\le(h-u)(\ell h+1-h)\le\ell(h-u).
\end{aligned}
$$
The first inequality uses u <= alpha, h >= 0, and the second uses h <= 1 <= ell and h-u >= 0. Integrating gives K/ell >= E(1-alpha)-delta, as well as K/ell >= 0 separately.

Put c=E(1-alpha) and b_0=2-E-c. Inserting this debit into (3) bounds the mass by
$$
(a-\delta)_+\bigl(b_0+\min(\delta,c)\bigr).\tag{4}
$$
Here b_0=1+(1-E)-s+s(1-E) >= 1 because s <= 1-E, while a <= 1. If a <= 0 the bound is zero. Otherwise we need only 0 <= delta <= a. On this range replace min(delta,c) by delta and multiply (both factors are nonnegative), giving
$$
(a-\delta)(b_0+\delta)=a b_0+(a-b_0)\delta-\delta^2\le a b_0.
$$
Finally, the exact algebraic identity alpha-a b_0=(1-E)ell(b_0-1) >= 0 proves the row bound. This also covers E=0 and alpha=0 whenever alpha >= E, and alpha=E=1; there are no divisions by E in this case.

Now suppose 0 <= alpha < E <= 1. Replace t by 1-alpha+k, allowed by (2). For the **fixed** V,W and W,Y kernels let H(a') be the integrated final deficit obtained by propagating 1-a'+k for a' in [0,E]. Its final completion is affine in a' for every y, because the two subsequent operations are linear in the message. Positive part and then integration preserve convexity. At a'=0 the message is pointwise >= 1; propagation across each arm preserves this pointwise lower bound because every compatibility column has integral >= 1. Thus H(0)=0. At a'=E the message is exactly the one used by the preceding alpha=E calculation (q=k), so H(E) <= E; that computation only used the stated properties of the replacement message and the last two arms. The chord on [0,E] gives H(alpha) <= alpha. Since the original t is pointwise no smaller than this message, its deficit is bounded by H(alpha). This part invokes E>0 only to take the chord; alpha=0 is explicitly covered.

## 5. Heavy last internal arm, E > 1

Let A_0 be the total normalized U,V arm mass, and r_0(v)=integral_U w(u,v) its degree at v. By the degree capacity of V, A_0+E <= 2, hence A_0 < 1. Replace t(v) by 1-p(v) where p(v)=(1-t(v))_+. This is min(t(v),1), so it only increases the ultimate deficit. The same product union bound gives p(v) <= (alpha+r_0(v)-1)_+ <= alpha r_0(v); the last inequality follows from (1-alpha)(1-r_0(v)) >= 0. Thus integral_V p <= alpha A_0 <= alpha; also p <= r_0 and p+k <= 1. Apply the two-step row lemma from §2 to V,W, Y using this p and the original last two arms. Its bound is integral_Y deficit <= integral_V p <= alpha. This includes alpha=0; E=1 was handled without any division by 1-E in the preceding section. The whole argument reverses for the column: after reversing, the roles of the two internal arm masses are exchanged, and either applicable case yields (1).

## 6. Quantitative slack, scope and consequences

In the row orientation one actually has
$$
\int_Y D(x,y)\le\alpha\,g(E),\qquad
g(E)=
\begin{cases}
1-(1-E)^3,&0\le E\le1,\\
2-E,&1<E\le2.
\end{cases}
$$
For E>1 this is the sharper bound alpha A_0 <= alpha(2-E) from §5. For E<=1 and alpha>=E, if a<=0 there is no deficit. Otherwise the proof of §4 yields
$$
\alpha-\int_Y D(x,y)\ge (1-E)\ell(b_0-1),\qquad
b_0-1=(1-E)^2+E(\alpha-E).
$$
Since ell>=1>=alpha, the right side is at least alpha(1-E)^3. The convex argument for alpha<E propagates this same coefficient g(E) from H(E) to alpha. This formula is also valid at E=0 and E=1. In particular every nonzero released row has **strict** budget slack when E differs from 1; the reversed statement uses the other internal arm mass. This is a slack statement for the local replacement, not a global count improvement or an equality characterization.

* **Arbitrary length.** Let X_0,X_1,...,X_k,X_{k+1} be **pairwise distinct** parts, k >= 2, and assume each X_i with 1 <= i <= k has precisely its two displayed neighbors in the original interaction graph. Any chord that meets an internal part would contradict that assumption, but an original X_0--X_{k+1} edge is allowed. Process from X_0 left to right with blocks of two, except for one final block of three if k is odd. Until the final block the right boundary is still an internal part, so no pre-existing edge joins the boundaries of the current block; previous valid suppressions only alter the edge across their own block. If a shortened arm has positive weight, the yet-unremoved internal parts still have exactly their two updated path neighbors. If a shortened arm has zero weight, the unremoved internal path attaches only to X_{k+1}; discard it from its now degree-one end, at a factor of at least d per leaf (or 2d for an isolated part). With no internal parts left there is no further requirement. If an original X_0--X_{k+1} edge is present, it remains throughout and the final block may update it, using the product rule proved above. The resulting smaller graph has Z(old) >= d^k Z(new). This corollary does not apply to repetitions of an endpoint, including a same-endpoint triangle petal. Later replacements can see arbitrary feasible fractional weights, which the theorem permits.
* This closes the three-part **local** gate without the proposed general bound on the **total** effective mass of a two-part replacement. That inequality, the isolated unbalanced degree-two part, same-endpoint triangle petals, and general dense cores remain unresolved here. In particular there is no proof of the full 2d^n conjecture or verified OMA submission.
* The earlier weighted-vs-integral passage for induction at smaller part numbers can be obtained by replacing every vertex by m clones in its own part when m is a common weight denominator. Realize each old edge weight w by an independently randomly relabelled mw-regular bipartite clone-link. The expected independent transversal count is m^n Z, the width and cap scale by m, and continuous approximation from below covers arbitrary real weights. Thus weighted output does not invalidate a smaller-n induction. This paragraph is not needed to prove the local theorem itself.
* Lean 4.33.1 checks the full finite rational oriented row theorem `three_internal_row`, including creation and interpolation of the first message, both light cases, the heavy branch, and the finite weighted Fubini identity. It also checks `reverse_completion` and `replacement_pointwise`; the column follows by applying the row theorem in reverse. Assembling the replacement into a graph-level weighted transversal count, the quantitative multiplier, the arbitrary-real statement, and the path corollary are presented as paper proofs, not stock OMA verification. Exact integer-numerator tests exercise both orientations including positive tight deficits, but are not a proof. See VERIFICATION.txt and BLOCKED.md. No Codex app/CLI/Work, public write, lease, or official proof verifier was used.
