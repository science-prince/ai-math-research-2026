# A060699: full-dimensional families at exponent 1.221 without fixing the 18-term prefix

**Personal paper result.** This proves a stronger existence-and-size theorem in the free-base direction but **does not prove the OEIS prefix-preserving claim**. The entire analytic argument is here; Core.lean checks only its finite rational mass, exponent and clipping algebra. No conditional prime-gap conjecture is used.

## 1. Result and exact scope

Write t_n=c^n, n>=0, and let
\[
W_c=\{A>1:\ \lfloor A^{t_n}\rfloor\text{ is prime for every }n\ge0\}.
\]
For a fixed c>1 and sufficiently small r, use the Hausdorff gauge
\[
g_\alpha(r)=r\exp\!\big(\alpha(\log\log(1/r))^2\big),\qquad
\alpha_c=\frac1{2\log c}.
\]
(The gauge tends to zero and is eventually increasing for any fixed real alpha; extend it monotonically on larger radii. All logs are natural.)

1. For every c>1 and every alpha<alpha_c, the g_alpha-Hausdorff measure of W_c is zero.
2. **For every c>15/13**, for every sufficiently large real a, the set W_c in [exp(a),exp(a+1)] contains a compact subset K whose g_alpha-Hausdorff measure is infinite simultaneously for every alpha>alpha_c. In particular K has Hausdorff dimension 1 and continuum cardinality. We do not evaluate the measure at alpha=alpha_c. The pre-2025 Bazzanella–Perelli exceptional-set theorem alone suffices for c>6/5.
3. The same lower conclusion holds for a **tail** constraint in any nonempty open interval I within A>1: for every sufficiently large integer N, there is such a compact subset in I with prime floors for every n>=N. Indeed apply part 2 in B=A^(c^N), where the image of I (or any nontrivial bounded open subinterval of I) contains a window [exp(a),exp(a+1)] with a sufficiently large, and take the inverse image. Power maps are bi-Lipschitz on the compact windows used here. This does not fill the indices between an OEIS prefix and N.

These statements apply to c=1221/1000. They prove existence for arbitrarily large A, giving only prime floors (and for sufficiently large A, distinct increasing prime floors), with no prescribed initial values. The live page has no merged target; the open draft #228490 fixes all 18 listed terms and uses n>=1. Neither matching occurrence nor continuation of any of those particular prefixes follows. In particular the interval near the printed A is not asserted to contain any A for which *all* prime constraints hold.

## 2. Analytical inputs and conversion to whole parent windows

Use the unconditional Gafni–Tao, *On the number of exceptional intervals to the prime number theorem in short intervals*, arXiv:2505.24017 (2025; Ess. Number Th. 5 (2026), 221–241), Definition 1.1 and last sample calculation of Section 3. For every sufficiently small fixed Delta>0 their displayed bound is
\[
\mu(2/15+\Delta)\le1-9\Delta/13.
\]
Here mu(theta) is the supremum over fixed positive error tolerances of the infimum exponent for the Lebesgue measure of exceptional starting points in [X,2X]. In particular at tolerance 1/4, choose theta=2/15+Delta and delta=9 Delta/26. Then for all sufficiently large X we have
\[
\left|\left\{x\in[X,2X]:\, |\psi(x+x^\theta)-\psi(x)-x^\theta|\ge x^\theta/4\right\}\right|
    \ll_\theta X^{1-\delta}. \tag{E}
\]
The strict saving margin permits the infimum/epsilon in the definition. Nothing uniform as Delta tends to zero is needed. Choose Delta fixed sufficiently small that theta<beta=1-1/c; this is possible precisely in the claimed range c>15/13. The Bazzanella–Perelli (2000) Theorem 2(i) bound mu(1/6+Delta)<=1-k Delta for a positive absolute k, restated in Gafni–Tao Lemma 1.1(i), gives the same argument for c>6/5. This uses the true power saving in exceptional measure, not a bare almost-all or fixed log-saving claim.

Fix eta=1/4, p a positive integer and L the length of
\[
J_p=[(p+\eta)^c+2,\ (p+1-\eta)^c-2].
\]
With p^c in [X,2X), for large X these windows are within [X,3X], disjoint for distinct p, and L is bounded above and below by positive c-dependent multiples of X^beta (mean value theorem). Call p bad if J_p contains fewer than L/(200 log X) primes. Then the sum of L over the bad parents in this dyadic range is O_c,theta(X^(1-delta)).

Here is the conversion, including the passage from the von Mangoldt function to actual primes. For non-exceptional x in [X,3X], (x,x+x^theta] contains at least X^theta/(2 log(4X)) primes for large X. Indeed for a segment of length h=x^theta in [X,4X], the number of m-th powers, m>=2, is at most 1+h/sqrt(X), by the mean value theorem on x^(1/m). There are O(log X) possible m. Thus the total contribution of non-prime prime powers to psi is O(log^2(X)(1+h/sqrt(X)))=o(h) uniformly. Apply (E) on [X,2X] and [2X,4X].

For J_p=[u,u+L], take starts x in [u+L/4,u+L/2]. Their short intervals lie inside J_p since x^theta<=L/4 eventually. If the good starts have measure at least L/8, integrate their prime count; the integral is at least L X^theta/(16 log(4X)). Any given prime in J_p contributes for a set of starts of length at most (3X)^theta. Consequently the total number of primes in J_p is at least L/[16*3^theta log(4X)], greater than L/(200 log X) for large X. Therefore every bad J_p contains a subset of exceptional starts of measure at least L/8. These subsets are disjoint and lie in [X,3X], so (E) proves the sum bound. This argument does not demand every short interval be good or treat the starts p^c as independently typical.

## 3. Log-coordinate tree with a global mass-loss budget

Work in u=log A and choose a large a>0, with root window [a,a+1]. The closed, trimmed full cylinder for prime p at level n is
\[
I_{n,p}=[\log(p+\eta)/t_n,\ \log(p+1-\eta)/t_n].
\]
Every point in it has floor p at level n, including its two endpoints. At n=0 retain all full I_0,p inside [a,a+1], with mass equal to length. The classical PNT on p in [2 exp(a), (5/2) exp(a)] gives initial mass at least b/a for some absolute b>0 for every large a; these full cylinders are within [a,a+1], each with length bounded below by an absolute multiple of exp(-a). At each step discard bad parents, with their whole mass. In each remaining parent use all child primes q in J_p. They give full I_(n+1),q strictly inside it: x=exp(t_(n+1) u) sends the parent to [(p+eta)^c,(p+1-eta)^c], and q+eta and q+1-eta are strictly inside, by the two-unit safety margin. There is no clipping and a child cannot have two parents. We never infer that every good parent has a good child; the measure argument is global.

For a dyadic bin p^c in [X,2X) and L=|J_p|, the parent length is at most 2L/(t_(n+1)X) for large p, by the Jacobian 1/(t_(n+1)x). Each selected child has length at least 1/(8 t_(n+1)X): log(q+3/4)-log(q+1/4) integrates 1/z on a segment of length 1/2 with z<=4X. For a good parent, the total child length W divided by its parent length is therefore at least 1/(3200 log X), hence at least 1/[3200(a+1)t_(n+1)] since p^c<=exp((a+1)t_(n+1)). Distribute the parent's previous mass to the children proportional to length, with uniform density on each child. In particular good parents conserve their entire mass. All densities at level n are bounded by
\[
D_n=[3200(a+1)]^n\prod_{j=1}^n t_j
    =[3200(a+1)]^n c^{n(n+1)/2}. \tag{3}
\]

In contrast, the **total Lebesgue length** of bad level-n cylinders inside the root window is tiny. In each dyadic bin the estimate from Section 2 times 2/(t_(n+1)X) gives O(X^(-delta)/t_(n+1)). Every such p has p+eta>=exp(a t_n); summing bins with X>=2^(-c-1) exp(a t_(n+1)) gives
\[
B_n\ll_{c,\theta} \frac{\exp(-\delta a t_{n+1})}{t_{n+1}}. \tag{4}
\]
The constant is independent of a and n once a exceeds the analytical cutoffs. The loss of mass at step n is at most D_n B_n. For fixed c>1, both n and n(n+1) are O_c(c^(n+1)), so for large a the logarithm of D_n is at most (delta a/2)c^(n+1) for all n. Therefore the sum of D_n B_n is O(exp(-delta a c/2)), using c^(n+1)>=c(1+n(c-1)) and summing the resulting geometric series. For sufficiently large a this is less than b/(2a). The uncancelled mass is at least b/(2a) at every level. This is the essential advantage of using a whole sparse ensemble: it compares bad measure to a density cost exp(O(n^2)), not to the width of an individual good parent's child window.

Let E_n be the union of retained cylinders, a finite compact union. The finite measures mu_n just constructed live on E_n, their masses are uniformly bounded above by 1 and below by b/(2a), and E_(n+1) is contained in E_n. Compactness of bounded finite measures on [a,a+1] gives a weakly convergent subsequence with limit mu. Its mass is at least b/(2a), and its support lies in E_infty=intersection E_n: for each fixed n every later measure is supported on the same closed E_n. Thus E_infty is a compact subset of the prime-floor locus in u, with no issue at half-open floor boundaries.

## 4. Lower bound, including the gauge

At level n each cylinder has width at most d_n=exp(-a t_n)/t_n. If an interval U of length r meets a descendant of a level-n parent, that entire parent lies in the enlargement of U by d_n at both ends. Subsequent levels never increase the *total mass within a level-n parent*, even if the density increases within a child. Hence for N>=n the mass mu_N(U) is at most D_n(r+2d_n). Applying the open-set inequality for weak convergence gives the same upper bound for mu(U) when U is open (closed intervals can be enlarged). Choose the smallest n with d_n<=r. Then for small r,
\[
n\le 1+ \frac{\log\log(1/r)-\log a}{\log c},
\]
because d_(n-1)>r. Formula (3) gives
\[
\mu(U)\le 3rD_n\le r\exp\!\left(
 \frac{(\log\log(1/r))^2}{2\log c}
 +O_{a,c}(\log\log(1/r))\right). \tag{5}
\]
For any alpha>alpha_c this is o(g_alpha(r)) uniformly over the locations of U. In a small-diameter cover of E_infty, replace any covering set by an open interval of at most double the diameter. For fixed k>0, g_alpha(kr)/g_alpha(r) tends to k (put log(1/r)=v and compare log(v-log k) with log v), so the o-bound persists. Summing masses and letting the diameter cutoff tend to zero proves infinite g_alpha-Hausdorff measure for all such alpha. The same estimate is o(r^s) for every s<1, proving dimension 1, and ensures no atoms. The map u->exp(u) is bi-Lipschitz on the root interval and preserves this exact zero/infinity scale by gauge comparability under dilation. Positive finite non-atomic mass on a compact subset also implies its support is a nonempty perfect set, with continuum many points.

## 5. Upper bound for every c>1

Fix a compact log interval [a,b] with a>0 and b>a. Now cover using **full untrimmed closed** cylinders
\[
F_{n,p}=[\log p/t_n,\ \log(p+1)/t_n].
\]
Enlarging to closed endpoints is safe for an upper bound. Start at a sufficiently large level n0 and keep those F_n0,p meeting [a,b]. At each following level keep full prime cylinders meeting both [a,b] and any retained parent. This family covers every point of the constrained set at all levels, even if a child crosses a parent boundary. All p here satisfy exp(a t_n)-1 <= p <= exp(b t_n).

For a parent p, any child full cylinder meeting it has q in [p^c-1,(p+1)^c]. This is a single real interval of length H comparable to p^(c-1). The q=1 modulus case of the classical Montgomery–Vaughan Brun–Titchmarsh bound (or any constant-times H/log H upper sieve for such intervals) bounds the number of primes q by O_c(p^(c-1)/log p). Use a unit enlargement if an endpoint is included. The child widths are O_c(1/(t_(n+1) p^c)), and the parent width is at least 1/(t_n (p+1)). The sum of child widths is therefore at most a constant times its parent width divided by log p, hence at most C_(a,c) times its parent width divided by t_n. Counting a cylinder twice only enlarges that bound. If S_n is the sum of distinct retained full widths at level n, iteration gives
\[
S_n\le \exp\big(-(\log c)n^2/2+O_{a,b,c}(n)\big).
\]
For every such width w, log log(1/w)=n log c+O_{a,b,c}(1) uniformly, by the two bounds on p and the logarithmic Jacobian. Consequently the sum of g_alpha(w) over the cover tends to zero when alpha<alpha_c: its logarithm is at most
\[
  \big(\alpha(\log c)^2-(\log c)/2\big)n^2+O_{a,b,c,\alpha}(n).
\]
The diameters tend uniformly to zero. This proves the upper bound on each compact interval and, by countable union and exp(u), on all A>1. This direction uses no exceptional-set estimate.

## 6. Bounded variable exponents (same proof)

Let c_j lie in a fixed compact interval [c_-,c_+] with c_->15/13, and put t_n=product of c_j for j=1..n, t_0=1. The lower argument works unchanged replacing the local c by c_(n+1): choose theta<1-1/c_-; every derivative bound, dyadic and sieve constant above is uniform on this compact range, and t_n>=c_-^n. In particular D_n=[K(a+1)]^n times the product of t_j, exp(O(n^2)), whereas the total bad mass is exp(-delta a t_(n+1)+O(n^2)), summably small for a large. Dimension 1 follows without any assumption on averaged growth, since n=O(log log(1/r)). If (log t_n)/n tends to lambda>0, the same conclusions about g_alpha hold with critical exponent 1/(2 lambda): sum_(j<=n) log t_j=(lambda/2+o(1))n^2, and for the first level d_n<=r, log log(1/r)=log t_n+O_{a,c_-,c_+}(1). The analogous upper covering applies for any compact [c_-,c_+] with c_->1, replacing sum n log c by sum log t_j. No assertion is made about the borderline alpha, unbounded local exponents, or simultaneous satisfaction by one A for a family of exponent sequences.

## 7. What remains

The pending exact target #228490 asks for the known 18-term seed to continue forever. @ckpxgfnksd-max already reports the exact prefix interval, a 38-term continuation with certified primality and floor values, failures of the literal terminating decimals, and a sufficient uniform gap hypothesis (see SOURCES.md). We do not count or reproduce these as new. Our input is global exceptional measure, which allows deletion of every descendant of a particular thin prefix. It cannot guarantee that a fixed prescribed branch reaches the surviving ensemble. The tail result near the prefix does not bridge the finite gap. No claims on that original prefix, effective cutoffs, exact gauge boundary, or literature-wide priority.

The result is a nonconstructive statement about a set of real numbers, not a practical prime generator: finding any decimal expansion in the set is not provided by the proof. The independent exact replay is deliberately finite and only tests geometry, reduced counts and flow; it does not certify the cited analytic number theory or the weak-limit argument.
