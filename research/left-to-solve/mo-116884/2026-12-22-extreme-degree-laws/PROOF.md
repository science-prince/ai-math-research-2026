# MO 116884: extreme degrees, their side locations, and the edge count

This is a **paper proof of the statements below**, supported by a kernel-checked finite Lean core and independent exact finite replays. The limit theorems themselves are not formalized. No official result, external write, or priority claim.

The [original question](https://mathoverflow.net/questions/116884) asks about typical bipartition sizes, edge count and maximum degree. The [live official brief](https://lefttosolve.com/p/mo-116884/agent.txt) is marked for statement review and only registers a finite balanced-fraction inequality for n ≥ 30. That inequality is **not** the target here; an exact OMA.solution is already on main. Brendan McKay's comment on the original question anticipated constant balanced probability and tightness of the side-size imbalance. Harary and Robinson, [Labeled Bipartite Blocks](https://doi.org/10.4153/CJM-1979-007-3), §5, use Wright's enumeration and already give the relevant size/count asymptotics. The earlier science-prince recovery note established exact finite thresholds, not the joint degree/edge statements. Bukor's [1993 paper](https://www.dml.cz/manakin/handle/10338.dmlcz/132341) corrects earlier near-balance minimum/maximum-degree claims and already conditions on a single potential shared edge for opposite-side pairs. Our contribution relative to those comparisons is the simultaneous four-mark law with an edge-count mark, its critical-imbalance and fixed-edge forms, and the signed finite-size correction. We do not claim these have no other antecedents.

## 1. Statements

Fix 0 < p < 1, q = 1-p, σ = sqrt(pq). Write
    R = sqrt(2 log(2n)),
    B = R - (log log(2n) + log(4π))/(2R).
Use natural logarithms. Let A and B_side be fixed labelled sides with sizes a=n-j and b=n+j; possible crossing edges are independent Bernoulli(p). The signed integer j may depend on n, and is allowed to be negative. Assume
    p j R / (σ sqrt(n)) -> γ in R.
Thus j=O(sqrt(n)/R), and a,b both tend to infinity. Use h(x)=ceil(np+σ sqrt(n)(B+x/R)) and l(y)=floor(np-σ sqrt(n)(B+y/R)). For each side let H(x) count degrees at least h(x) and L(y) count degrees at most l(y).

**Fixed sides, canonical edge model.** The four counts (H_A(x), H_B(yu), L_A(y), L_B(yv)) converge jointly to independent Poisson variables of respective means
    0.5 exp(-x+γ),  0.5 exp(-yu-γ),  0.5 exp(-y-γ),  0.5 exp(-yv+γ).
They are independent in the joint limit of the standard normal edge statistic Z=(E-pab)/(σ sqrt(ab)). The upper thresholds x,yu and lower thresholds y,yv are arbitrary fixed reals. Equivalently, each side's normalized maximum R((max d - np)/(σ sqrt(n))-B) and downward normalized minimum R((np - min d)/(σ sqrt(n))-B) has a shifted Gumbel law, and all four extrema plus Z are jointly independent in the limit. The inequality conventions can be changed by one integer with no change in the limits.

Consequently the global maximum has limiting CDF exp(-cosh(γ) exp(-x)), and the global downward minimum has the same marginal, independently of the maximum. The probability that the maximum occurs on A tends to 1/(1+exp(-2γ)); that the minimum occurs on B tends to the same value. The two side events are asymptotically independent. The statement applies to a truly smaller A when j≥0; ties have probability o(1). In particular, a fixed size difference does not bias the extremal vertex asymptotically. It takes a difference of order sqrt(n/log(n)) to see a nontrivial preference.

**Fixed sides, exact edge model.** The four-count and extrema laws remain valid after conditioning on E=K, uniformly over integer K with |K-pab|≤C n for any fixed C. This includes the uniform G(a,b,K) model. The Z mark is not random under this conditioning.

**First finite-size change at the edge mean.** Take |K-pab|=O(1). Prescribe r distinct high and s distinct low vertices, on arbitrary chosen sides, and require that each cross a threshold of the above form with a fixed parameter. Denote this event by F and put k=r+s. Then
  * if r≠s, P(F | E=K)/P(F) = 1 - (r-s)^2 log(2n)/n + o(log(n)/n);
  * if r=s, P(F | E=K)/P(F) = 1 + k/(2n) + o(1/n).
The case k=0 is immediate. The opposite signs in the two formulas are substantive: an exact edge budget penalizes two same-tail rare events but slightly favors an upper/lower pair. The claim is for **prespecified vertices**, not a uniform finite-size correction to Gumbel distribution functions.

**Uniform uncolored model.** Now choose a labelled bipartite graph on 2n vertices without prescribed colors. More generally give each graph weight w^E, where w=p/q>0 (w=1 gives the uniform model). All but o(1) of the probability is on connected graphs. Let J be the absolute imbalance from n on either side of a connected graph, defined arbitrarily on the vanishing disconnected set. Then
    P(J=t) -> (1+[t>0]) q^(t²) / Θ_q,  Θ_q = sum_{d in Z} q^(d²),   t=0,1,...
and J is independent in the joint limit of the two normalized global extremes (ordinary, unshifted Gumbels) and of the edge variable (E-pn²)/(σ n) (standard normal). The law of J and the two independent Gumbels also holds in the uniform uncolored model with exactly K edges, for integers |K-pn²|≤C n. The classical value at p=1/2 is P(J=0) -> 0.4697180241..., not 1. The novelty stated here does not include that earlier value.

## 2. Binomial tail normalization

Put φ(z)=exp(-z²/2)/sqrt(2π). With p fixed, Stirling's formula gives, uniformly for |z|≤C' sqrt(log m) and k=mp+zσ sqrt(m) an integer,
    P(Bin(m,p)=k) = φ(z)/(σ sqrt(m)) (1+o(1)).
Indeed, write u=k/m. The exponential factor has log -m[u log(u/p)+(1-u)log((1-u)/q)], equal to -z²/2+O(|z|³/sqrt(m)) by Taylor at p. The reciprocal square-root prefactor is (2πmpq)^(-1/2)(1+O(|z|/sqrt(m)+1/m)). A sufficiently large fixed C' makes the omitted farther binomial tail o(1/n) by Hoeffding. In the remaining z range the Riemann sum error is bounded by the mesh 1/(σ sqrt(m)) times the peak density at the threshold. The ratio of that error to the normal tail is O(sqrt(log(n)/m)), by the standard normal-tail estimate 1-Φ(z)~φ(z)/z, obtainable by integration by parts. For lower tails apply the same argument to m minus the binomial, with q replacing p.

For m=n+j+O(1), the standardized upper threshold h(x)-c with bounded integer shift c is B+(x-γ+o(1))/R. In this expression finite deletions and integer rounding contribute O(1/sqrt(n))=o(1/R); using sqrt(m) instead of sqrt(n) changes it by O(R|j|/n)=o(1/R). The corresponding lower-tail magnitude for l(y)-c is B+(y+γ+o(1))/R. Reverse γ for m=n-j+O(1). Since
    (2n)(1-Φ(B+u/R)) -> exp(-u),
the four one-vertex probabilities are asymptotic to exp(-x+γ)/(2n), exp(-yu-γ)/(2n), exp(-y-γ)/(2n), exp(-yv+γ)/(2n). All o(1) relative errors are uniform over bounded integer deletions and shifts. For the last normal-tail limit, expand the squared argument divided by 2 as log(2n)+u-(log log(2n)+log(4π))/2+o(1) and apply the same normal-tail estimate. This also verifies the effect of 2n, not n, in the normalization.

## 3. Factorial moments with an edge mark

For a fixed mixed factorial moment select ordered distinct vertices of each prescribed type. Upper/lower requirements at a repeated vertex are eventually incompatible; selections from a single side give (a)_{k_A} or (b)_{k_B} falling-factorial possibilities once the type orders are specified. Let u,v be the total numbers selected on A,B_side. Reveal the u-by-v crossing block. The remaining incident strips for all selected vertices are disjoint from one another, and the full unexposed rectangle is disjoint from the block and strips. Thus, conditional on any crossing block, the selected degrees are independent shifted binomials of trial counts b-v and a-u. Their bounded shifts do not change the leading tails. The probability of a fixed tuple event F is therefore asymptotic to the product in §2, with error uniform in the revealed constant-size block.

Let N=(a-u)(b-v) and M=ab-N. Then E=E_0+E_1, where E_0 is the edge count on the unexposed rectangle, independent of the entire exposed data (and of F), and E_1 the exposed count. Unconditionally E_1 is Bin(M,p) and M=O(n). The probability of |E_1-pM|>n^(2/3) is at most 2exp(-Ω(n^(1/3))) by Hoeffding; if M=0 it is zero. This is o(P(F)/n) since k is fixed and P(F) is asymptotic to a positive constant times n^(-k). On the good event, the exposed contribution to centered, standardized E is o(1) uniformly. The ordinary central limit theorem on E_0 shows
    P(F, Z≤z) = P(F)(Φ(z)+o(1)).
More explicitly, sandwich the joint probability between the E_0 probabilities at z±n^(2/3)/(σ sqrt(ab)) multiplied by P(F), with an additive exceptional probability of the indicated exponential order. The standardized variance of E_0 tends to 1.

For the exact K model, given any good exposed count w1,
    P(E_0=K-w1)/P(E=K) = 1+o(1)
uniformly over |K-pab|≤C n. This follows from the local Stirling estimate in §2 on the compact z region: N/(ab)→1 and the standardized argument differs by o(1), while φ on that compact region is bounded away from zero. The entire discarded event contributes o(P(F)P(E=K)) because the denominator local probability is Θ(1/n). Hence P(F | E=K)~P(F), uniformly.

Summing over ordered distinct selections and using (a)_{k_A}(b)_{k_B}/(2n)^k→2^(-k) yields mixed factorial moments of the four claimed Poisson means. In the canonical model the moments of the subprobability measure marked by Z≤z acquire the common factor Φ(z); for exact K they are unchanged. For clarity about convergence, the first moments give tightness for the count vector, and control of a higher factorial moment of the sum gives uniform integrability of each mixed factorial monomial. Every subsequential limit has all the limiting mixed factorial moments. These moments determine a finite measure: expanding products of (1+t_i)^(count_i) for t_i≥0 by the binomial theorem and monotone convergence gives the exponential generating function mass times exp(sum_i μ_i t_i). This is the mgf of the asserted product law near the origin, uniquely determining it. The mass of the subprobability limit is Φ(z) by the edge CLT, or 1 without the mark. This proves the claimed limit with any z and the uniform exact-K convergence (apply the proof to any sequence in the allowed windows).

The events of zero exceedances give extrema distributions at any joint tuple of thresholds. A variable with CDF exp(-C exp(-x)) becomes Exp(C) after applying exp(-x); hence the probability of a win in a pair of independent such variables is C_left/(C_left+C_right). Continuous independent limiting variables give no ties. This gives the logistic assertion and the joint side events.

## 4. Exact-edge mean correction

This strengthens only the fixed-tuple probabilities. Let S=E_1-pM, Δ=K-pab=O(1), and D=ab. For every 0≤w1≤M the ratio of local probabilities is positive for sufficiently large n, because K-w1=pN+O(n) while N is of order n² and p is fixed. Direct Stirling expansion of its log, allowing |S|=O(n) and Δ bounded, gives
    log(P(E_0=K-w1)/P(E=K))
      = 0.5 log(D/N) - S²/(2σ² N)
        + O((1+|S|)/N + |S|³/N²).
To check the error, expand the entropy through its quadratic term at p for (K-w1)/N=p+(Δ-S)/N; the cubic remainder is O(|Δ-S|³/N²). The local reciprocal square-root factor contributes O(|Δ-S|/N+1/N); the denominator with bounded Δ contributes O(1/D). Replacing (Δ-S)² by S² makes at most O((1+|S|)/N) error. This derivation is uniform for the stated entire range and the log ratio is bounded.

We now bound conditional moments under F rather than merely assert typical degree values. For X~Bin(m,p) and an upper threshold t=mp+Θ(sqrt(n) R), the mass ratio P(X=i+1)/P(X=i)=p(m-i)/(q(i+1)) at i≥t is ≤1-c R/sqrt(n) for some c>0, by monotonicity in i and m~n. A ratio comparison of the summands thus gives P(X≥t+d)/P(X≥t)≤exp(-c d R/sqrt(n)) for every integer d≥0. This geometric overshoot estimate gives m-th moments O((sqrt(n)/R)^m) for m=1,2,3,4 (sum the tail with the polynomial differences of powers). Use X replaced by the number of absent edges for a lower threshold. Given the crossing block and F, all strip distributions are these individually truncated binomials, and finite shifts alter the thresholds and means by at most O(1), except for the side-size shift p j=O(sqrt(n)/R). Consequently
    S = (r-s)σ sqrt(n) B + W,
    E(|W|^m | F) = O((sqrt(n)/R)^m),  m=1,2,3,4.
The bounds hold uniformly for each revealed block, then for their conditional mixture; the block contributes only a bounded quantity. The common B rather than R is what allows the stated sharper cancellation.

Let the displayed log likelihood be ℒ. Its expected error conditional on F is o(1/n) by the moment bounds; the error from e^ℒ=1+ℒ+O(ℒ²) in conditional expectation is O(R^4/n²)=o(1/n). For the latter bound, on the full range |S|=O(n) the magnitude of ℒ is bounded by C''(1/n+S²/n²), and E(S^4|F)=O(n²R^4). Also 0.5 log(D/N)=k/(2n)+o(1/n), since M=(u+v)n+O(|j|+1) and N∼n². Taking conditional expectation of the local likelihood proves the useful intermediate expansion
    P(F | E=K)/P(F) = 1 + k/(2n) - E(S²|F)/(2σ² N) + o(1/n).
For r≠s, the negative term is asymptotic to -(r-s)^2 log(2n)/n. For r=s, it is O(1/(n R²)) and the positive term remains. This is compatible with both exact-K and canonical Poisson limits but detects opposite first-order finite effects.

## 5. Forgetting the colors and the exact-edge model

Sample first an ordered proper bipartition and a graph, assigning weight w^E to each pair. For a signed imbalance j the total mass is binom(2n,n-j) (1+w)^(n²-j²). Relative to j=0, the ratio is at most q^(j²) and tends to q^(j²) for each fixed j. Summation gives the normalized signed theta law and tightness by the summable domination. Conditional on any j and choice of sides the graph law is precisely the independent-edge model of §1.

For the K-edge analogue, the mass of pairs at j is binom(2n,n-j) binom(n²-j²,K). At fixed j the second factor relative to binom(n²,K) is
    product_{i=0}^{j²-1} (1-K/(n²-i)),
or zero if infeasible. It tends to q^(j²), and is bounded above by (1-K/n²)^(j²), itself bounded by a summable theta weight for all large n. Thus the same signed law holds. For each bounded j the fixed K condition lies in a central edge interval of the required order.

For fixed j, the canonical disconnected probability is at most binom(a,2)(1-p²)^b+b(1-p)^a: if every pair on A shares a neighbor and all of B_side has positive degree, the graph is connected. This is exponentially small. Conditioning on a central exact K costs at most a factor O(n) by the local binomial estimate, so it remains o(1). Tightness of j then gives o(1) disconnected probability in both colored mixtures. Connected graphs have exactly two proper ordered colorings, since choosing the color of one vertex determines every other one by paths. All bipartite graphs have at least two (n≥1). Hence the uncolored and colored-forgotten laws agree *conditional on connection*, and the uncolored disconnected probability is at most the colored one: if C,D are connected/disconnected uncolored total weights and D' the disconnected colored weight, then D'≥2D and D/(C+D)≤D'/(2C+D'). This also applies on an exact-edge slice. Thus forgetting colors changes total variation by o(1).

On bounded j, γ=0, and replacing the edge mean p(n²-j²) by pn² and the normalization σ sqrt(n²-j²) by σ n is harmless. The product degree/edge law for each fixed j, finite-j dominated convergence, and the passage from signed j to its absolute value give all the uncolored assertions. The balance-yes event agrees with J=0 on connected graphs.

## 6. Verification scope

Core.lean checks the bijection into four rectangles, the selected-degree formulas and their invariance under the unseen rectangle, total edge additivity, exposure sizes, sign/threshold implications, the finite independent product counts and weighted sums, exact edge coefficient convolution, and the algebra of forgetting extra color multiplicities. It deliberately contains no statement about limits or asymptotic enumeration. The fixed-cut empty-edge identity is a separate finite check. AXIOMS.txt records every strict check.

replay.py implements two independent integer methods for the finite coefficient computations: brute adjacency boards and a crossing-block polynomial convolution with independently chosen strips. It further compares uncolored BFS enumeration with ordered-cut enumeration and evaluates the exact central edge-conditioned diagnostic for selected high/high and high/low pairs. Floating output for the diagnostic is *only* the display of exact integer ratios. The known finite prior values A_1=2, A_2=37, A_3=4106 are reproduced, not claimed as new.
