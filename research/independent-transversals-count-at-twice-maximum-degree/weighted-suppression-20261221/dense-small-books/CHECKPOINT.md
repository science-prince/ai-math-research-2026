# Independent transversals: arbitrary attachments on four-page books

Work on the [registered count at parts of size twice the maximum degree](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree). This is a strictly partial theorem in the weighted setting of the earlier cactus and book-block stages (personal [PR #275](https://github.com/science-prince/ai-math-research-2026/pull/275)). Deeper (GPT-6.2 Sol max); root independently replayed the checked source. It is not the full Lean graph theorem or a stock OMA solution.

**Theorem.** In a tree of blocks made of bridges, cycles, and book blocks with at least four pages, the normalized independent transversal count is at least 2 per nonempty component. A connected component with at least two blocks has count at least 9/4. These are (2d^n) and ((9/4)d^n) factors for the corresponding (n)-part graph. Arbitrary cut parts are allowed in books with at least four pages, clearing the previous restrictions at four and five pages. The restricted three-page and diamond patterns below also qualify.

## Setup and product bound

Normalize each part to mass 2, weighted degree at most 1, and put (c=3/4). At the root of a block with fixed choice and branch spend (s), the desired invariant is message at least (c(2-s)). Previously proved ingress bounds for edges and cycles already use precisely this invariant. A marked nonroot choice of in-block degree (t') has a descendant product at least (c(1+t')): its children have envelopes (c(2-s_i)), total spend at most (1-t'), and their product is at least (c(2c)^{r-1}(2-∑s_i)) for (r≥1). An unmarked choice factor is exactly 1. Thus a mark can always be paid at cost (c), and selectively retaining the degree bonus can improve this.

For fixed poles (x,y) with conflicts into pages (a_i,b_i), their page compatibility factor is (C_i=∫(1-w_x)(1-w_y)≥2-a_i-b_i). If there are (k≥2) pages, summing (A=∑ a_i≤1,B=∑ b_i≤1),
$$
∏_i(2-a_i-b_i)≥ 2^{k-2}[(2-A)(2-B)-∑ a_i b_i].
$$
Apply (∏(1-z_i)≥1-∑z_i) first in (a) with denominators (2-b_i≥1), viewing it as a mixture of (a=0,e_i) with weights (1-A,a_i). Repeat in (b). The normalized endpoint values are 4, 2, 1, 0 for both zero, one zero, different unit vectors, or identical unit vectors.

## Pole root

Fix (x); write (a_0) for its chord degree, (R=2-a_0), (A=∑a_i) and (s=a_0+A). Let (χ=1-f) be the chord compatibility and (γ_i=∫(1-w_x)w_y), (X_i=∫_Q χ γ_i). Then (C_i=(2-a_i)-γ_i), (∑γ_i≤1,∑ X_i≤ R,X_i≤2-a_i). Write (r≥q) for the two largest (a_i), and (P_*=∏_{i≥3}(2-a_i)). Bernoulli gives at least
$$
P_*(2-r)(2-q)[R-∑ X_i/(2-a_i)].
$$
If (r≥a_0), the sum is at most (1+(r-a_0)/(2-q)); this gives at least (P_*(2-r)(R-A)). If (r≤a_0), bound the sum by (R/(2-r)); the result is (P_*R(1-r)(2-q)≥ P_*(2-r)(R-A)), by the inequality checked as `pole_small`. Bernoulli now gives ((2-r)P_*≥2^{t-2}) for (t) book pages.

If the opposite pole is marked, keep the factor (c(1+G)), where (G=∑γ_i≤1) is a lower bound on its full degree. Put (L'=∑γ_i/(2-a_i)). Since ((1+G)(1-L')≥1+G-2L'), integrate against (χ) and use the individual (X_i) caps to get (≥ c(R-A)∏_i(2-a_i)≥ c2^{t-1}(R-A)). The remaining marks on pages cost (c) each. This covers all pole-root patterns for (t≥3) and (t=2) when the opposite pole is marked or at most one page is marked.

## Page root and the exceptional four-page case

Fix the root page choice and trim the two pole measures by its compatibilities. The trimmed masses (p,q∈[1,2]) satisfy (u=p+q-2=2-s∈[1,2]), (p,q≥u). Let (f) be the chord, (M=∫f), with trimmed row and column degrees (a_0,b_0); remaining page degrees (a_i,b_i) sum to (A,B) pointwise. These degrees do not exceed the original ones. Set (α_i=∫_P a_i,β_i=∫_Q b_i,D=∑α_iβ_i,c_i=α_i+β_i≤2,S=∑ c_i≤ p+q). By the chord and degree caps,
$$
∫(1-f)(2-A)(2-B)≥∫(1-f)(1+a_0+b_0)≥ pq+(p+q-3)M≥pq.
$$
Indeed the unadjusted baseline is (pq+(p+q)M), and the removed part is at most (3M). The integrated collision debit is at most (D). A marked pole improves the resulting lower bound by factor (2c): in the leading product ((1+A+a_0)(2-A)≥2(1+a_0)), with analogous inequality at the other pole; the debit grows by at most 2 per marked pole. Also (4D≤∑ c_i^2≤ 4+u^2) by convex concentration of masses with cap 2 and total (≤ u+2). Thus (pq-D≥2u-1-u^2/4≥ cu). With (j) marked poles and (k) other marked pages the resulting factor relative to (cu) is at least (2^{t-3}(2c)^j c^k). This suffices for all (t≥5); for (t=4) only three marked other pages with neither pole marked remain.

For this exception, if (pq-D≥8u/9) then the baseline plus the three factors (c) suffices. Otherwise, with (x=max c_i), the bounds (pq≥2u) and (D≤min(1+u^2/4,x(u+2)/4)) give (u<13/10,x>40/27). Aggregate the two smaller pages to upper-bound their debit, then the sum of two group imbalances squared is at least (((S-2p)_+)^2/2), by Cauchy since total (α≤ p). Thus
$$
D≤ \operatorname{capScore}(x,S,p)=\frac{x^2+(S-x)^2}{4}-\frac{((S-2p)_+)^2}{8}.
$$
This score is nondecreasing in (S≥ x) when (x≤2p), hence bounded by its value at (u+2). Swap poles so that (p=u+v≤q=2-v). If (x≤19/10), also (u+2-x<33/10-40/27<19/10); the exact `capScore_fine` inequality then gives (D≤ pq-8u/9), contradiction. In detail, bound the two squares by ((19/10)^2+(u+1/10)^2); with the penalty, the remaining margin is (g(u)+v(2-u-v)/2), where (g(1)=7/225) and (g(u)-g(1)=(u-1)(101/180-(u+1)/8)≥0).

So (x>1.9). For the dominant remaining page retain its degree bonus (1+η), where (η) is its total conflict degree to the trimmed poles; (0≤η≤1) and (∫η=x). Its enhanced page factor is pointwise at least (2C_i-1/10), because the omitted integral with (1-η) has mass less than (1/10). After separating out (c^3), the strengthened integral is at least (2F_bare-(1/10)4pq), using the other page factors at most 2 each. The bare bound was (F_bare≥ 2cu). By (p+q<33/10,u≥1), `doubling_bonus` gives the strengthened integral at least (16u/9), and restoring (c^3) yields (cu).

## Diamond at a lone page root, and graph assembly

For a two-page book with no nonroot marks and a page root, trim poles as before. Put (T=1-a_1,U=1-b_1) for the other page and (τ=∫ T,σ=∫ U). They obey (τ≤ p,σ≤ q,τ+σ≥ u), and chord degrees at each pole are at most (T,U). The surviving page mass is at least (T+U). Because (T+U≤1+TU) and (f≤1), subtracting the chord costs at most (min(τ,σ)+τσ). Thus the envelope is at least (qτ+pσ-min(τ,σ)-τσ), which is at least (cu) by `diamond`. For example, when (τ ≤ σ), take (σ=max(τ,u-τ)); in the two intervals about (τ=u/2) the excess over the central value factors as ((u/2-τ)(2p-1-τ-u/2)) or ((τ-u/2)(1+u/2-τ)). The central value is (u/2+u^2/4≥ cu).

Three-page books may have at most one page cut part if there are no pole cut parts, at most two page cut parts with one pole cut part, and arbitrary attachments with two pole cut parts. Indeed a page root has (k) fewer marked pages than the total by one, and ((2c)^jc^k≥1) in the stated patterns; pole roots already handle any marks. For diamonds it suffices that all cut parts are poles or that a single cut part is a page. A chordless two-page book is a cycle. Standalone books retain the prior baseline (2^{t-2}(2+2M)≥2). The earlier block-tree proof applies using the strengthened ingress invariant at every accepted block. Root a multi-block connected graph at any cut part with at least two branches, integrate mass 2 there, and use the product bound (c(2c)^{r-1}): this yields at least (9/4). Components multiply.

## Verification boundary

The exact rational Lean module proves 11 principal statements, including the scalar cap, exceptional-(t=4) inequalities, and the diamond envelope. The integral arguments, real-weight transport and graph assembly are paper, with exact finite tests as supplemental checks only. The Python verifier independently evaluates supported roots and marks for every listed degree-one template and exact sampled fractional weights. This does not prove the unrestricted interaction graph or the remaining small-book attachment patterns.
