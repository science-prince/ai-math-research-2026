# Sparse minimum imbalance for bipartite graphs without a prescribed cut

This is a separate mathematical stage of original queue #55, [MO 116884](https://mathoverflow.net/questions/116884/structure-of-almost-all-bipartite-graphs). Its subject is the critical sparse regime, with no fixed or planted bipartition in the graph population. It is distinct from our [earlier fixed-density degree and edge laws](https://github.com/science-prince/ai-math-research-2026/pull/324) and from the registered finite inequality, which [already has a proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-116884.lean). The limit results here are paper proofs. The Lean core checks the component-flip bijection and the exact minimum-imbalance interval calculation, not the probability limits.

## Models and results

There are 2n labelled vertices. A graph is simple and bipartite, with a graph counted **once**, independently of how many bipartitions it has. Use either model:

- Edge-weighted: give each graph G weight w_n^{e(G)}, with w_n = p_n/(1-p_n), where p_n = (log n + c + o(1))/n, c fixed real.
- Exact-edge: choose uniformly among such graphs with exactly m_n edges, m_n/n = log n + c + o(1); in this model set p_n = m_n/n² (an auxiliary density).

Let I be the number of isolated vertices and let D be the minimum of ||A|-n| over proper bipartitions (A,B). Thus D=0 means that at least one exactly balanced bipartition exists. Set
\[
\lambda=e^{-c}, \qquad \gamma_n=\sqrt{p_n/\pi},\qquad
\pi_\lambda(k)=e^{-\lambda}\lambda^k/k!.
\]
The following hold in both models:

1. There is one nontrivial component containing all nonisolates with probability 1-O(p_n). The number I tends in law to Poisson(\lambda), and connection tends to e^{-\lambda}. In the model that weights graph-and-cut pairs equally before forgetting the cut (at the same edge weights or edge count), the isolate mean would be 2\lambda, not \lambda.
2. For every fixed integer k≥0, the following difference tends to zero uniformly in integers d≥0:
\[
 \frac{\Pr(D=d,I=k)}{\gamma_n}
 -
 \pi_\lambda(k)
 \begin{cases}
   k+1,&d=0,\\
   2e^{-p_n d^2},&d\ge1 .
 \end{cases}
\]
Summing over k gives \(\Pr(D=0)\sim(1+\lambda)\gamma_n\) and uniformly for d≥1,
\[
 \Pr(D=d)/\gamma_n=2e^{-p_nd^2}+o(1).
\]
In particular \(\sqrt{p_n}D\) converges to the absolute value of a centered normal of variance 1/2, independently of I. At **exact balance** the limiting conditional law of I is tilted by the factor (k+1)/(1+\lambda). Equivalently, it is a mixture of Poisson(\lambda) and 1+Poisson(\lambda) with respective probabilities 1/(1+\lambda), \lambda/(1+\lambda). Consequently \(\Pr(\text{connected}\mid D=0)\to e^{-\lambda}/(1+\lambda)\). For any sequence of positive integers d with \(\sqrt{p_n}d\) bounded, the conditional isolate law given D=d instead remains Poisson(\lambda).
3. Let \(S_n=\binom{2n}{n}(1-p_n)^{-n^2}\) in the weighted model and \(S_n=\binom{2n}{n}\binom{n^2}{m_n}\) in the exact-edge model. The total weight or number of all uncolored graphs is asymptotic to \(\tfrac12 e^{-\lambda} S_n/\gamma_n\); that of the balanced subset is asymptotic to \(\tfrac12 e^{-\lambda}(1+\lambda)S_n\).
4. The leading exceptional nontrivial component is an isolated edge: the probability of one large component, I isolated vertices and **exactly one** two-vertex component is asymptotic to \(\tfrac12\lambda^2 p_n\). All remaining graphs without a unique nontrivial component, except this case, have probability O(p_n²). Conditional on the isolated-edge case, I still tends to Poisson(\lambda). "Large" in item 4 means more than n vertices.

### 1. Ordered cuts and exact de-biasing

Write P_C for the auxiliary probability law on pairs (G,(A,B)), where (A,B) is an ordered proper bipartition, with pair weight w_n^{e(G)} in the first model and all admissible pairs equally likely in the second. Conditional on a cut, edges are independent with probability p_n, or are an m_n-element subset of the crossing rectangle, respectively. Write P_U for the intended uncolored law. If C(G) counts all connected components, including isolates, there are exactly 2^{C(G)} ordered proper bipartitions: each component permits two flips independently. This holds also for isolated vertices, and the Lean proof represents a flip relative to a fixed coloring by the XOR of the two colors on a component. Thus with \(\rho=2^{1-C(G)}\),
\[
 \Pr_U(E) = \mathbb E_C[\rho\,1_E]/\mathbb E_C[\rho]
\]
for graph events. The same weighting gives a coupling of the uncolored graph with a uniformly chosen proper ordered cut. If \(Z_C,Z_U\) are their total unnormalised masses, \(Z_U=\tfrac12 Z_C\mathbb E_C[\rho]\). Since \(2n>0\), \(0<\rho\le1\). On the good event with one nontrivial component, \(\rho=2^{-I}\).

Write J=|A|-n, so the dimensions of a cut are a=n+J and b=n-J. Relative to J=0, the weight of J=j is
\[
 R_n(j)=\frac{\binom{2n}{n+j}}{\binom{2n}{n}}
 \begin{cases}
     (1-p_n)^{j^2},&\text{weighted},\\
     \binom{n^2-j^2}{m_n}/\binom{n^2}{m_n},&\text{exact-edge}.
 \end{cases}
\]
Treat an infeasible binomial coefficient as zero. In the second case its ratio is the product of the j² factors \(1-m_n/(n^2-i)\) for 0≤i<j², if feasible, so both expressions are bounded above by \(e^{-p_nj^2}\). On |j|≤L/\sqrt{p_n} for any fixed L, the central binomial ratio is \(1+o(1)\) uniformly: for j≥0 it is \(\prod_{t=1}^j (n-t+1)/(n+t)\), with log \(O((|j|+1)^2/n)\). The canonical power equals \(e^{-p_nj^2}(1+o(1))\) uniformly there by \(p_n^2 j^2=O(p_n)\). For the exact-edge product, \(i/n^2=O(1/(p_n n^2))\), so expanding each log about \(\log(1-p_n)\) gives total error \(O(p_nj^4/n^2)=o(1)\). Gaussian Riemann sums and the global bound give
\[
 \sum_j R_n(j)\sim1/\gamma_n,\quad
 \sup_j\big|\Pr_C(J=j)/\gamma_n-e^{-p_nj^2}\big|\longrightarrow0,\quad
 \sup_j\Pr_C(J=j)=O(\gamma_n).
\]
For the uniform absolute estimate use compact scaled j first and the Gaussian bound outside. The same bound and an integral tail estimate show \(\Pr_C(|J|>2\sqrt n)=o(p_n^2)\): the tail after normalization is \(O(e^{-p_n(2\sqrt n-1)^2}/\sqrt{\log n})=O(n^{-4}/\sqrt{\log n})\).

### 2. Small components at a scale finer than the local law

Henceforth first condition on |J|≤2\sqrt n. All estimates here are uniform there (or on |J|≤K\sqrt n for any fixed K). For a vertex set of size s=r+t with r vertices in A and t in B, the cross-boundary forbidden set has size
\[
    F=r(b-t)+t(a-r)\ \ge\ s(n-|J|)-s^2/2.
\]
If the set is a connected component of size s≥2, it contains a spanning tree on those vertices and every boundary edge is absent. There are at most s^{s-2} spanning tree candidates by the labelled-tree count, ignoring the bipartition. For one crossing tree with \(\ell=s-1\) required edges disjoint from the forbidden set, in the independent model the joint probability equals \(p_n^\ell(1-p_n)^F\). In the exact-edge model, with \(N=ab\), it equals
\[
 \frac{(m_n)_\ell}{(N)_\ell}\,
 \frac{(N-m_n)_F}{(N-\ell)_F},
\]
where falling factorials count ordered draws; the probability is zero if infeasible. It is bounded by \((m_n/N)^\ell\exp[-(m_n-\ell)F/(N-\ell)]\). For \(2\le s\le n\) we have \(m_n/N\le 2p_n\) and \((m_n-\ell)/(N-\ell)\ge(\log n-O(1))/n\), since \(\ell<n\) and \(N\le n^2\). The canonical probability satisfies the same bounds. Up to s≤n/log n, the forbidden exponential is at most \(n^{-s}e^{O(s)}\). This follows by multiplying the lower bound for F by the lower rate, since \(p_n |J|=o(1)\) and \(s\log n/n\) is bounded. Using \(\binom{2n}{s}s^{s-2}\le (2en)^s/s^2\) shows the expected number of such components is at most \(C^s p_n^{s-1}\) for a fixed C. For \(n/\log n<s\le n\), F≥0.49ns for large n, making the same expected number at most \(n(C'\log n)^s n^{-0.48s}\). This range has superpolynomially small total. In particular components of sizes 2 through n occur with probability O(p_n), sizes 3 through n with O(p_n²).

If there is no component of sizes 2 through n and the graph is not empty, there is exactly one component larger than n plus isolated vertices. The empty graph is absent in the exact-edge model and has probability \(q_n^{ab}\) in the weighted model, negligible even relative to p_n². Thus uniformly the bad probability is \(O(p_n)\), which is \(o(\gamma_n)\). This stronger scale is needed to justify the point probabilities below, not merely convergence in distribution.

### 3. Isolates and their joint local effect

Let X and Y be isolates on the two ordered sides. For fixed nonnegative integers r,s their joint falling moments, conditional on j, are
\[
 (a)_r(b)_s
 \begin{cases}
     q_n^{F'}, &\text{weighted},\\
     (N-m_n)_{F'}/(N)_{F'}, &\text{exact-edge},
 \end{cases}\qquad
 F'=rb+sa-rs,
\]
where \(q_n=1-p_n\), \(N=ab\). The exponent is the size of the union of incident edges of the prescribed vertices. For |j|≤2\sqrt n, \(F'=(r+s)n+O(\sqrt n)\), \(F'=O(n)\). In the exact-edge case the log of the product differs from \(F'\log(1-m_n/N)\) by \(O((m_n/N)(F')^2/N)=o(1)\). In either case the avoidance probability is \(n^{-(r+s)} e^{-c(r+s)}(1+o(1))\) uniformly, using \(F' p_n^2=o(1)\) and \(m_n/N=p_n(1+O(1/n))\) in the second model. The joint factorial moments therefore tend uniformly to \(\lambda^{r+s}\). This yields uniform joint convergence in distribution to independent Poisson(\lambda) variables by the factorial moment method: for each sequence of admissible j the first moments give tightness, higher moments give uniform integrability of lower moment polynomials, and the exponential generating identity for independent Poisson factorial moments determines the limit. To see determination, expand \((1+t_1)^X(1+t_2)^Y\) for nonnegative t_i and apply monotone convergence, obtaining \(\exp(\lambda t_1+\lambda t_2)\); this finite moment generating function near the origin determines the law. Uniform convergence follows by the sequence criterion, and on the discrete count space it implies convergence in total variation (finite boxes plus tight tails). In particular there is a uniform second-moment bound on I=X+Y in the cutoff, a fact also immediate from the first two displayed factorial moments.

Since \(\Pr_C(\mathrm{bad})=O(p_n)\) and \(\Pr_C(|J|>2\sqrt n)=o(p_n^2)\), we may replace \(\rho\) by \(2^{-I}\) with mean absolute error \(O(p_n)\). Then
\(\mathbb E_C[\rho]\to\mathbb E[2^{-Z}]=e^{-\lambda}\), \(Z\) being Poisson(2\lambda). Thus the scaled weighting halves the Poisson mean, and the Gaussian law of \(\sqrt{p_n}J\) is asymptotically independent of the counts even after the tilt: on the cutoff, expectations of bounded functions of (X,Y) converge uniformly, so factor while integrating J. Under the uncolored coupling, (X,Y) tends to independent Poisson(\lambda/2) variables. Connection agrees with I=0 outside the exceptional probability.

On the good event orient the giant the same way as A,B in the sampled cut. Its left size is \(n+j-X\). Assigning any t from 0 to I isolates to the left realizes all signed imbalances \(j-X+t\). Flipping the giant negates this range after reassigning the isolates, so the minimum absolute imbalance is unchanged by whether it is flipped. Consequently
\[
 D\le d\ \Longleftrightarrow\ -Y-d\le j\le X+d.
\]
For each fixed pair X=x,Y=y, there are k+1 eligible integers j when d=0, where k=x+y; if d≥1 exactly two distinct values j=x+d and j=-y-d give \(D=d\). The latter statement uses the difference between the intervals at d and d−1. All these integer facts are proved in Lean.

For fixed x,y, replace the indicator of D=d by that algebraic condition in P_C and the weight \(\rho\) by \(2^{-k}\); the error is uniformly \(O(p_n)=o(\gamma_n)\) without requiring any dependence estimates on the bad event. In the cutoff each conditional probability of (x,y) tends uniformly to \(\pi_\lambda(x)\pi_\lambda(y)\); multiply by the stated uniform local formula for J and sum over its at most k+1 or 2 admissible values. A displacement of at most k has uniformly \(o(1)\) effect on \(e^{-p_n j^2}\) compared to \(e^{-p_n d^2}\), since \(e^{-u^2}\) has bounded derivative and \(\sqrt{p_n}k\to0\). Probabilities of J outside the cutoff contribute \(o(\gamma_n)\). Summing finitely many pairs x+y=k, dividing by \(\mathbb E_C[\rho]\), and using \(2^{-k}\pi_{2\lambda}(k)/e^{-\lambda}=\pi_\lambda(k)\) proves the joint local law.

For completeness the summation over k is uniform at the local scale. On the good event, D=d implies \(\big||j|-d\big|\le I\): for d=0 use the feasible interval; for d≥1 the two endpoints give it. Thus on I≥K, |j|≤2\sqrt n, this joint event has conditional probability at most \(C/\max(K,||j|-d|)^2\) by the uniform second moment. Since P_C(J=j)≤C'\gamma_n and any nonnegative integer value of \(||j|-d|\) is taken at most four times, the total is \(O(\gamma_n/K)\) uniformly in d. The outside-cutoff and bad probabilities are \(o(\gamma_n)\); the same bound holds after reweighting because \(\rho\le1\) and the denominator tends to a positive constant. Thus all asserted marginal local formulas follow. On the good event the inequality \(|D-|J||\le I\) also follows directly from the allowed interval, proving the half-normal limit with count independence and eliminating any need to sum local approximation errors over a growing number of cells. Dividing the joint local formula by the marginal proves the conditional laws, including connectivity given balance since the exceptional probability is \(o(\gamma_n)\).

The relation \(Z_C=S_n\sum_jR_n(j)\), the de-biasing identity, and the balance probability give the weight/count asymptotics in item 3.

### 4. Leading rare component and its de-biased coefficient

Let L denote number of isolated edges (components of size two). Still within |j|≤2\sqrt n, a marked crossing edge is isolated precisely when present and all other incident edges, numbering 2n−2, are absent. Thus canonically
\(\mathbb E_C[L\mid j]=ab\,p_n\,q_n^{2n-2}\sim\lambda^2p_n\).
In the exact-edge model the corresponding expression is
\[
 ab\, (m_n/(ab))\,\frac{(ab-m_n)_{2n-2}}{(ab-1)_{2n-2}}\sim\lambda^2p_n,
\]
using the same log-product estimate as for isolates. Two distinct isolated edges must be disjoint. There are at most \(a^2b^2\) ordered pairs, each with two required edges and \(4n-6\) forbidden incident edges. The same product bound gives \(\mathbb E_C[L(L-1)\mid j]=O(p_n^2)\). In both models, conditional on a given marked isolated edge, the residual graph is the same fixed-cut model with dimensions a−1,b−1, with p unchanged or m_n−1 exact edges. Its isolate probabilities have the same factorial-moment limit, since the residual size parameter n−1 has the same limit c. The conditioned removed endpoints are not isolates, so the isolate law on the marked event is the residual law. This gives uniformly for each fixed i
\[
 \mathbb E_C[L 2^{-I}1_{I=i}\mid j]
   \sim \lambda^2p_n\, 2^{-i}\pi_{2\lambda}(i), \qquad
 \mathbb E_C[L 2^{-I}\mid j]\sim \lambda^2p_n\, e^{-\lambda}.
\]
For passing from the L-marked expectation to the event of precisely one isolated edge accompanying a giant, the difference on L≥2 is bounded by \(\mathbb E[L(L-1)]\); on L=1 with another component of size 3 through n it is bounded by its O(p_n²) probability. If L=1 and there is no giant or component of size 3 through n, the graph has only one edge. Its probability is negligible by the binomial zero/one-edge formula (or is zero for exact m_n>1). In the total expectation the discarded J tail is negligible here as well. For a probability with a bounded event indicator this follows from \(\Pr_C(|J|>2\sqrt n)=o(p_n^2)\); for the L-marked expectation, \(L\le n\) and the explicit O(n^{-4}/sqrt(log n)) tail suffices. On the specified event there are \(I+2\) components, hence the extra factor 1/2 in \(\rho\). Divide by \(\mathbb E_C[\rho]\to e^{-\lambda}\) to get item 4 and its conditional isolate law.

The paper establishes these limits for the two explicitly defined graph populations; it does not claim that a fixed planted balanced-cut graph has the same law, or that any of the limits were checked by the official Lean verifier.
