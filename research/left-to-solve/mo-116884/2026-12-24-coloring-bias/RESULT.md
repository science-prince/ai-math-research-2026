# Strict monotonicity and the exponentially small coloring bias in balanced bipartite graphs
## MO 116884, original queue #55, 2026-12-24

**Scope.** Labeled simple bipartite graphs, including isolates and the empty graph, with no coloring supplied. [MO 116884](https://mathoverflow.net/questions/116884) asks whether almost all bipartite graphs on $2n$ vertices admit an equal split. The archived registered Lean theorem only asks for a $5/9$ upper bound at $n\ge30$ and already had a proof on official main; see the archived snapshot (which recorded [the existing proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-116884.lean)) and prior local PROOF.md. The known limiting-ratio argument also precedes this work. This staged result proves strict monotonicity, quantitative coloring bias, and a fixed-order asymptotic enumeration for the uncolored denominator; no priority, stock-check, or official PR claim is made. The graph enumeration and analytic reductions are paper proofs. Bias.lean kernel-checks 17 declared orientation/multiplicity, cancellation, arithmetic and finite-ratio statements; replay.py independently computes the finite counts.

## Notation and results

Let $B_m$ count the above graphs on a fixed $m$-set and $A_n$ count those on $2n$ labels with at least one equal split. Define
\[
 S_m=\sum_{a=0}^m {m\choose a}2^{a(m-a)},\quad
 T_m=S_m/2\ (m\ge1),\quad D_n=\tfrac12 {2n\choose n}2^{n^2}.
\]
These last two are graph counts weighted by the numbers of unordered proper colorings, all or balanced respectively. Write $P_n=A_n/B_{2n}$ for the required probability, $q_n=D_n/T_{2n}$ for the coloring-weighted probability, and $x_n=2nS_{2n-1}/S_{2n}$. Then for **every** $n\ge1$,
\[
  P_{n+1}<P_n,\qquad P_n>q_n.
\]
More precisely, as $n\to\infty$,
\[
 \frac{P_n}{q_n}
 =1+x_n+x_n^2-2n^2\,4^{-n}+O(n^3\,8^{-n}).
\]
Here $x_n/(n2^{-n})$ tends to
\[
 c=\frac{2\sum_{j\ge0}2^{-j(j+1)}}{\sum_{j\in\mathbb Z}2^{-j^2}}
 =1.189203999903\ldots,
\]
so after subtracting the **exact** first correction $x_n$, the coefficient at scale $n^2 4^{-n}$ tends to $c^2-2=-0.585793846614\ldots$. Using only the limiting constant in place of $x_n$ is not precise enough to resolve that second term.

## 1. Coloring count and denominator: a missing second term

A proper ordered 2-coloring is a choice of an ordered pair of disjoint blocks covering the vertex set, with edges crossing between the blocks. Fixing a block of size $a$ gives $2^{a(m-a)}$ edge sets. For a graph with $r$ connected components there are $2^r$ proper ordered colorings, since each component has exactly two choices, even for a singleton. Equivalently $2^r$ is the number of ways to split the graph into two labeled subgraphs on disjoint unions of its components. Therefore
\[
 S_m=\sum_{k=0}^m {m\choose k} B_kB_{m-k},\qquad B_0=1.
\]
This is exact, and important: $S_m/2$ is not $B_m$.

A uniform estimate makes the convolution useful. Put $Z_m={m\choose \lfloor m/2\rfloor}2^{\lfloor m^2/4\rfloor}$. Then $Z_m\le S_m<3Z_m$. For even $m$, the comparison series is $1+2\sum_{j\ge1}2^{-j^2}<3$; for odd $m$, it is $2\sum_{j\ge0}2^{-j(j+1)}<3$. These follow from $j^2\ge2j$ for $j\ge2$ and $j(j+1)\ge2j$ for $j\ge1$. By Vandermonde, the product of the central binomial coefficients for $k$ and $m-k$ is at most $\binom{m}{\lfloor m/2\rfloor}$ (the corresponding term uses index $\lfloor k/2\rfloor+\lfloor(m-k)/2\rfloor$, whose binomial coefficient is at most the central one). Hence
\[
 \frac{S_kS_{m-k}}{S_m}\le18\,2^{-k(m-k)/2};
\]
for even $m$ the constant can be $9$. For a fixed $K\ge0$, the sum of this bound times $\binom{m}{k}$ over $K+1\le k\le m/2$ is $O_K(m^{K+1}2^{-(K+1)m/2})$. Indeed up to $m/4$ majorize $\binom{m}{k}$ by $m^k$; the ratio of successive majorants is at most $m 2^{-m/4+1/2}=o(1)$. Beyond $m/4$ the sum is bounded by $18\cdot2^m 2^{-3m^2/32}$.

Define reciprocal coefficients $d_0=1$ and $\sum_{i=0}^k {k\choose i}d_i B_{k-i}=0$ for $k>0$. For every fixed $K$,
\[
 B_m=\sum_{k=0}^K{m\choose k}d_kT_{m-k}
       +O_K\!\left(T_m m^{K+1}2^{-(K+1)m/2}\right).
\]
To see this, first approximate $T_m$ by the $k=0,\ldots,K$ terms $\binom{m}{k}B_kB_{m-k}$ of its symmetric convolution; the residual obeys the preceding tail bound since $B_j\le S_j$. In the displayed candidate right hand side, expand each $T_{m-i}$ using truncation $K-i$. For fixed $i$, $\binom{m}{i}T_{m-i}/T_m=O_i(m^i2^{-im/2})$ by the same comparison bound; thus all errors remain at the stated scale. Group the finite double sum by $k=i+j$, and apply the exact reciprocal identity, leaving $B_m$.

From $B_1=1,B_2=2,B_3=7$ we obtain $d_1=-1,d_2=0,d_3=-1$. In particular
\[
 1-B_{2n}/T_{2n}=x_n+O(n^3 8^{-n})
\]
with no genuine second exponential term. The component explanation is that an isolated vertex next to a connected giant component contributes one coloring excess. Two isolated vertices contribute three; a detached edge contributes one. If the isolated-vertex contribution is expressed using $T_{2n-1}$, it overcounts the single-isolate cases in the odd remainder with multiplicity two, canceling exactly the combined three-plus-one from two isolates and one detached edge in the even graph. The reciprocal coefficient argument above gives controlled errors and arbitrary fixed orders (the next term of $B_m$ is $-\binom{m}{3}T_{m-3}$).

## 2. Balanced numerator and the sharp second bias

Let $u_n=1-A_n/D_n$, the fraction of unordered balanced colorings in excess over one per graph. For a graph with a distinguished connected giant component, fix one orientation of that component, with signed imbalance $d$; the number of unordered balanced colorings equals the number of orientations of the other components that sum to $-d$. One isolate gives at most one choice and no excess. Two isolates give two choices exactly when $d=0$ and at most one otherwise. A detached edge has imbalance zero in either orientation, giving two choices exactly when $d=0$. These identities are kernel-verified for any integer $d$, as is the general complement-orientation correspondence.

Let $D^{\rm conn}_{n-1}$ count connected balanced graphs on $2n-2$ labels. For $n\ge4$, the total excess from the last two possibilities is exactly $2\binom{2n}{2}D^{\rm conn}_{n-1}$. All remaining excess is at most the number of balanced colored graphs with no component on at least $2n-2$ vertices. Such a graph has a union of components of size $k$ with $3\le k\le n$: take the complement of the giant if one exceeds $n$; otherwise take a component of size at least three, or accumulate components of size at most two until reaching three, producing three or four vertices. The same reasoning with threshold two applies to all graphs contributing any balanced excess (exclude the connected and giant-plus-singleton cases).

With the balanced cut fixed, a $k$-set containing $i$ vertices of one side and $k-i$ of the other has $kn-2i(k-i)\ge kn-k^2/2$ potential cut edges to its complement. All must be absent if it is a union of components. Uniformly over balanced cuts, a union bound gives
\[
 \Pr(\exists\hbox{ isolated }k\text{-set with }r\le k\le n)
 \le \sum_{k=r}^n {2n\choose k} 2^{-kn+k^2/2}
 = O_r(n^r2^{-rn})
\]
for fixed $r=1,2,3$. For the final bound, up to $n/2$ use the majorants $(2n)^k2^{-kn+k^2/2}$ (consecutive ratio at most $2n\,2^{-n/2+1/2}$); beyond $n/2$ use the bound $2^{2n-3n^2/8}$. The $r=1$ result also gives $D^{\rm conn}_{n-1}=D_{n-1}(1+O(n2^{-n}))$. Because $D_{n-1}/D_n=n\,2^{-2n+1}/(2(2n-1))$,
\[
 u_n=2n^2\,4^{-n}+O(n^3\,8^{-n}).
\]
Together with Section 1 and $x_n=O(n2^{-n})$, the identity $P_n/q_n=(1-u_n)/(B_{2n}/T_{2n})$ yields the claimed expansion. For the value of $c$, write $S_{2n}=Z_{2n}R_n$ and $S_{2n-1}=Z_{2n-1}R'_n$. Then $Z_{2n-1}/Z_{2n}=2^{-n}/2$ exactly. By termwise convergence and summable bounds, $R_n\to\sum_{j\in\mathbb Z}2^{-j^2}$ and $R'_n\to2\sum_{j\ge0}2^{-j(j+1)}$. The latter is at most $8/3$ and the former at least $2$, already proving $c^2-2<0$. Numerical decimals use finite dyadic sums with a geometric tail bound.

## 3. No finite extrapolation: strict monotonicity and positive bias

Let $\delta_n=1-B_{2n}/T_{2n}$. Since $B_k\le S_k/2$ for $k>0$, the exact convolution and the even-$m$ comparison in Section 1 imply
\[
 0\le \delta_n\le\frac92 \sum_{k=1}^n{2n\choose k}2^{-kn+k^2/2}.
\]
For $n\ge30$, $z=2n\,2^{-n/2}<1/2$, and the sum on $k\ge2$ is at most $z^2$ by using $kn-k^2/2\ge kn/2$ and $\sum_{k\ge2}z^k/k!\le z^2/(2(1-z))$. The $k=1$ term is at most $3n2^{-n}$. Thus $\delta_n\le19n^2 2^{-n}<1/2$. For $u_n$ the same calculation with actual $k=1$ exponent $n$ gives $u_n\le5n^2 2^{-n}$.

Terms of $R_n$ are individually nondecreasing in $n$: for fixed $|j|\le n$ their binomial factor is the product of $(n-h)/(n+1+h)$ for $0\le h<|j|$, increasing in $n$, and the unrepresented terms are zero. The $j=\pm1$ terms alone increase by $1/((n+1)(n+2))$. Since $R_n<3$, $q_n-q_{n+1}>1/(9(n+1)(n+2))$. Meanwhile
\[
 P_n\ge q_n-u_n,\qquad P_{n+1}\le q_{n+1}+2\delta_{n+1}.
\]
The combined error $u_n+2\delta_{n+1}$ is at most $26n^2 2^{-n}$, since $(n+1)/n\le31/30$. This is strictly below the preceding gap: $234 n^2(n+1)(n+2)<2^n$ for $n\ge30$, by checking 30 and observing that the successive polynomial ratio is $(n+1)(n+3)/n^2<2$. The final integer comparison is kernel verified.

For positive bias at $n\ge30$, consider graphs with one isolate and a connected remaining graph with sides $n-1,n$. The count of such connected graphs is at least $\tfrac12 Z_{2n-1}$. To see this, fix the smaller side, count all crossing graphs, and bound the probability of a union of components of size $1\le k\le n-1$ by the same cut calculation with at least $k(n-1)-k^2/2\ge k(n/2-1)$ crossing edges. The sum is at most $z'/(1-z')<1/2$ with $z'=2n2^{1-n/2}$; every connected graph has unique smaller side. The isolate is unique, so its graph contributes exactly one excess to $T_{2n}$. Consequently $\delta_n\ge n2^{-n}/3$ using $R_n<3$. For balanced excess we can start the cut sum at $k=2$, as above. For $2\le k\le n/2$, the cut exponent is at least $3kn/4$; summing gives at most $4n^2 2^{-3n/2}$. The remaining $k$ give at most $2^{2n-3n^2/8}\le2^{-2n}$. The combined bound for $u_n$ is smaller than $n2^{-n}/3$ at 30 and remains so: after division by $n2^{-n}$ each bound decreases. Hence $\delta_n>u_n$ and $P_n>q_n$.

Finally, the exact finite replay covers $1\le n\le30$ (29 successive strict inequalities and all 30 positive biases). No extrapolation from these counts is used. The graph count is validated independently from the arithmetic proof: connected crossing-graph counts come from Möbius inversion of the partition of the smaller side induced by common neighbors, and a distinguished least label splits off each component canonically. A size-possibility mask records all achievable first-color-class sizes without double counting graphs admitting multiple cuts. The uncolored totals agree independently with the square-root convolution above at all 60 sizes; literal edge-set and anchored-cut enumeration also agrees on all four counts for $2,4,6$ vertices. The prior finite threshold archive is credited for its exact table and related constituent counting methods; the new inequalities and color-bias expansion are distinct.

## 4. Consequence for other graph invariants: total variation

Project uniform ordered colored pairs to their underlying graph (probability $w/T_{2n}$ where $w=2^{r-1}$ for $r$ components), and compare with the uniform uncolored law (probability $1/B_{2n}$). For $n\ge30$, $B_{2n}>T_{2n}/2$. Thus precisely the connected graphs have smaller mass under the projected colored law. If $C_{2n}$ counts connected bipartite graphs, the total variation distance is exactly $(C_{2n}/B_{2n})\delta_n$ for these $n$.

More sharply, the difference between $T_{2n}-B_{2n}$ and $B_{2n}-C_{2n}$ is the sum of $w-2$ over disconnected graphs; only graphs with at least three components contribute. Each such graph has a cut into unions of components with at least two vertices on each side (for $n\ge4$, by the same component-size argument above). Its total colored mass is bounded by the Section 1 convolution tail beginning at $k=2$: for each specified split at size $k$ there are exactly $S_k S_{2n-k}$ fully colored graphs with no edges between the two blocks. Consequently $(B_{2n}-C_{2n})/T_{2n}=\delta_n+O(n^2 4^{-n})$. Expanding shows that total variation is $x_n-x_n^2+O(n^3 8^{-n})$. This controls the loss in approximating **any** graph statistic by the colored model, and the estimate is sharp at first order in total variation, not just a coupling upper bound.

For example, in the colored model the imbalance of a selected ordered cut has distribution proportional to $\binom{2n}{n+j}2^{-j^2}$ for $-n\le j\le n$, and conditional on $j$ the number of edges is binomial with $n^2-j^2$ trials and success probability $1/2$. These exact mixtures approximate the one-uniform-coloring augmentation of the uncolored model with the same total variation bound, since the conditional law of the coloring given the graph is uniform in both cases.

## Reproduction

Run bash verify.sh /path/to/lean (Lean 4.33.1). This checks the byte manifest, strict Lean kernel audits, exact finite recurrence, replay of the excess formulas, and agreement of the Lean literal arithmetic table with the recomputed graph counts. The numerical residuals are diagnostics only, not proofs of asymptotic error bounds.
