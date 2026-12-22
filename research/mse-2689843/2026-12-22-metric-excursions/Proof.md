# MSE-2689843: a quantitative excursion law under the interval return distribution

Research stage; not a solution or a reduction proposed for the registered fixed seed. The exact main theorem on [Left to Solve](https://lefttosolve.com/p/mse-2689843) is that the forward orbit of 2 is unbounded. Neither almost-everywhere statements nor the distribution results below imply that. The known conservation/ergodicity of the Boole map goes back to [Adler and Weiss (1973)](https://research.ibm.com/publications/the-ergodic-infinite-measure-preserving-transformation-of-boole). The calculation below is self-contained; do not assert publication novelty without a wider literature comparison. [Original question](https://math.stackexchange.com/questions/2689843/has-it-yet-been-proven-that-x-n1-x-n-frac1x-n-with-x-0-2-is-unboun).

## Statements

Let T(x)=x−1/x. Take the absolute values on successive returns to (−1,1). Off the endpoints and their countable collection of preimages, the returns define a map G on (0,1) with first return time τ. Start with uniform Lebesgue measure λ on the entry magnitude interval (0,1), i.e. normalized Lebesgue starting in (−1,1), not Lebesgue on the whole line and not the orbit of a chosen point.

Define h(y)=(y+sqrt(y²+4))/2, H_n=h^n, B_n=H_n², q_n=H_n(1), and a_n=1/q_n. For n≥0, τ>n precisely on (0,a_n), up to endpoints, and λ{τ>n}=a_n. There is a continuously differentiable C on [0,1] with C' itself continuously differentiable such that, uniformly in y,
  B_n(y)=2n−(1/2)log n+C(y)+O(log n/n).
Consequently
  a_n=(2n)^(−1/2)[1+(log n)/(8n)−C(1)/(4n)+O((log n)²/n²)].
Thus sqrt(n) λ{τ>n}→1/sqrt(2).

Let L be the transfer operator for G, with respect to λ. Write ρ=C'/2, a positive probability density. The density of G(x) conditional on τ(x)>m differs from ρ by O(1/m) in the supremum norm plus Lipschitz seminorm. In particular ρ is given by a convergent product:
  ρ(y)=(B_1'(y)/2) * product_{i=2}^∞ (1−B_i(y)^(−2))^(−1).
Let ψ=Σ_{i≥0} L^i(1−ρ), converging in Lipschitz norm. With S_{m,k}=λ{max_{0≤j<k} τ(G^j(x))≤m}, uniformly in k≥1 and for large m,
  log S_{m,k}=−k a_m−k a_m² [1/2+ψ(0)]+O(a_m²+k a_m³).
In particular, for each fixed t>0,
  log S_{floor(t k²),k}
     = −1/sqrt(2t) − [1/2+ψ(0)]/(2t k) + O_t(log k/k²).
The Fréchet limit is exp(−1/sqrt(2t)); successive excursions are not assumed independent. The correction is a formula for a coefficient, not a reported numerical value.

## Proof

1. The restriction g(u)=u−1/u on u>0 is strictly increasing, and h is its positive inverse. Starting at x∈(0,1), the first signed iterate flips sign with magnitude 1/x−x. Subsequent iterates keep the sign until return and apply g to that magnitude. For a prescribed return magnitude y∈(0,1), undoing n−1 outside steps and the first signed step gives the n-th inverse branch
   v_n(y)=1/H_n(y).
Its image is (a_n,a_{n−1}), since H_n(0)=H_{n−1}(1) for n≥1. Hence the tail set claim. Countable inverse images of partition endpoints are null and are dropped from statements about λ.

2. Squaring g(H_n(y))=H_{n−1}(y) gives
   B_n=B_{n−1}+2−1/B_n.
Since H_1(y)≥1 on [0,1], it follows for n≥1 that n≤B_n(y)≤2n+1. Summing gives B_n(y)=y²+2n−Σ_{i=1}^n 1/B_i(y), hence |B_n−2n|≤1+Σ_{i≤n}1/i. The differences (1/B_i(y)−1/(2i)) are uniformly O(log(i+1)/i²). Their infinite series converges uniformly with tail O(log n/n). The harmonic sum minus log n has a finite limit with error O(1/n), by comparing the sum to ∫1/x on consecutive unit intervals. This proves the expansion, including existence of C. Taylor expansion of the reciprocal square root at 2n gives the claimed a_n.

3. Define d_n=H_n' and p_n=−v_n'. The derivative of h at u is h(u)²/(1+h(u)²). Therefore p_n=d_n/B_n=d_{n−1}−d_n and 0<p_n≤1/2, because p_n=d_{n−1}/(1+B_n), d_0=1, and 0<d_n≤1. Furthermore d_n=product_{i=1}^n (1+1/B_i)^(−1)→0 uniformly, since B_i≤2i+1 and log(1+1/B_i)≥1/(B_i+1). Thus Σ_{n≥1}p_n=1 and Σ_{n>m}p_n=d_m. The derivative of log p_n is
   2 Σ_{i=1}^n d_i/[H_i(1+B_i)] − 2d_n/H_n;
its absolute value is at most 2Σi^(−3/2)+2≤8. Each v_n is 1/2-Lipschitz. The formulas Lf(y)=Σ_{n≥1}p_n(y)f(v_n(y)), P_m f=Σ_{1≤n≤m}p_n(f∘v_n), and A_m=L−P_m now converge uniformly for continuous bounded f, because the total tail is d_m→0. Branch change of variables gives ∫Lf=∫f and ∫A_m f=∫_0^{a_m}f. Also L1=1 and ∫d_m=a_m.

4. Differentiating the square recurrence gives B_n'=B_{n−1}'/(1−B_n^(−2)) for n≥2. Therefore B_n'=B_1' product_{i=2}^n (1−B_i^(−2))^(−1); note that B_1'>0 smoothly on [0,1]. The product is bounded by product_{i=2}^∞ (1−i^(−2))^(−1)=2. The logarithms, and their derivatives, have tails bounded by O(1/n) and O(1/n²), respectively: the terms are O(i^(−2)) and O(i^(−3)) because B_i' is uniformly bounded. So B_n' converges in C^1 with error O(1/n). Since B_n−2n+(1/2)log n converges uniformly by step 2, its derivative limit is C'. From d_m/a_m=(B_m'/2)[q_m/H_m] and H_m(0)=q_{m−1}=q_m−a_m, the bracket differs from 1 by O(1/m) in C^1. Thus d_m/a_m→ρ=C'/2 in C^1 at rate O(1/m), and positivity and ∫ρ=1 follow from step 3. Starting uniformly, the restricted pushforward of λ from τ>m has density d_m, giving the conditional landing claim.

5. Here is a uniform mixing proof. Put D=8, A=4D. Let C_A be the positive densities on [0,1] with log-Lipschitz constant at most A. Both L and normalized P_m preserve the cone: termwise log-Lipschitz constants are at most D+A/2=3D because the v_n are 1/2-Lipschitz, and sums preserve the ratio bound. Normalization preserves it too. Outputs of L on this cone are bounded below by e^(−3D), since they have integral 1 and log-variation ≤3D. Take ε=e^(−3D)/4. For f∈C_A, Lf=ε+(1−ε)f_* with f_*∈C_A. This uses the derivative bound of the scalar function s↦log(e^s−ε) on e^s≥e^(−3D), namely at most 4/3. Iteration and L1=1 give ||L^r f−1||∞≤(e^A+1)(1−ε)^r.

   For signed Lipschitz u of integral zero, choose Γ=2(||u||∞+Lip(u)/A) unless u=0. Then 1+u/Γ∈C_A, yielding ||L^r u||∞≤C_0 θ^r ||u||Lip, where θ=1−ε>1/2 and ||u||Lip=||u||∞+Lip(u). In addition
      Lip(Lu) ≤ D||u||∞+(1/2)Lip(u).
   Indeed Σ|p_n(y)−p_n(z)|≤D|y−z| after integrating |p_n'|≤D p_n; for the argument replacement use the contraction v_n and Σp_n=1. Iterating that inequality and summing a geometric series shows ||L^r u||Lip≤C_1 θ^r ||u||Lip.

6. Use f_0=1, f_{j+1}=P_m f_j/(1−β_j), with β_j=∫_0^{a_m}f_j. These are exactly the normalized densities after successive escapes are excluded. In particular S_{m,k}=product_{j<k}(1−β_j). All f_j lie in C_A and have uniformly bounded Lipschitz norm. Step 4 gives ||d_m||Lip=O(a_m). The same tail-weight inequality as in step 5, using Σ_{n>m}p_n=d_m, strengthens to ||A_m u||Lip≤C a_m ||u||Lip. Thus E_j=f_{j+1}−Lf_j has integral zero and norm O(a_m), since E_j=(β_j Lf_j−A_m f_j)/(1−β_j) and β_j=O(a_m). Summing L^r E_j with step 5 yields ||f_j−1||Lip=O(a_m) uniformly in j.

7. To keep the second-order term, step 4 and a_m~(2m)^(−1/2) give
   A_m f_j = d_m + A_m(f_j−1) = a_m ρ+O(a_m²) in Lipschitz norm.
Also Lf_j=1+O(a_m) and β_j=a_m+O(a_m²), so E_j=a_m(1−ρ)+O(a_m²) in the same norm, uniformly. The error has integral zero, hence summing via step 5 gives
   f_j=1+a_m Σ_{0≤i<j} L^i(1−ρ)+O(a_m²)
in Lipschitz norm. The partial sums have uniformly bounded Lipschitz norms. Integrating over [0,a_m] gives
   β_j=a_m+a_m² Σ_{0≤i<j} [L^i(1−ρ)](0)+O(a_m³).
Now log(1−β_j)=−β_j−β_j²/2+O(a_m³) uniformly. The partial-sum values differ from ψ(0) by O(θ^j), which sums to O(1). Summing the logs proves the uniform formula for S_{m,k}. Replacing m by floor(t k²) in the expansion from step 2 proves the limit and its first correction.

## Verification boundary

BooleExcursion.lean uses one-import core Lean 4.33.1 with --trust=0. It independently verifies the generic ordered-field algebra, signed orbit/tail predicate and cutoff (including square-root realization identities), square-clock bounds, derivative-weight identity and finite telescoping. The real differentiability, probability/density statements, mixing and asymptotic expansions are proved on paper above, not Lean-kernel statements. Exact integer square-root interval and rational orbit tests live in replay.py; these are not proofs of the analytic limit. No project updates or submissions.
