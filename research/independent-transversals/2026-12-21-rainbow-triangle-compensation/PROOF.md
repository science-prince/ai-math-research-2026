# Five-part independent-transversal rank ratio with rainbow triangles

## Result and scope

Let \(d\ge1\), and let a finite simple graph of maximum degree at most \(d\) be partitioned into five parts, each of size \(2d\). Ignore edges inside a part. For a vertex \(x_i\in P_i\), let \(r_{ij}(x_i)=|N(x_i)\cap P_j|/d\). For each **actual** triangle \(T=(x_i,x_j,x_k)\) with three distinct part labels, define
\[
\tau(T)=\max(r_{ik},r_{jk})+\max(r_{ij},r_{kj})+\max(r_{ji},r_{ki}),
\]
where each term uses the two endpoints of one triangle edge and the third part label. Let \(A_5\) count independent full transversals and \(A_4\) count all independent four-part transversals summed over omitted labels.

If there are no rainbow triangles, or if their arithmetic mean of \(\tau(T)\) is at least \(1\), then
\[
25A_5\ge 2d\,A_4.
\]
Equality holds precisely for the split cycle from the previous stage: the five parts are arranged in a cycle, each part divides into two \(d\)-pools, and edges are the facing \(K_{d,d}\) on each interface. In particular the inequality and equality classification hold for **all graphs when \(d\le3\)**. For \(d\ge4\) this also covers genuinely triangular graphs, e.g. whenever every rainbow triangle's six directed degrees within its three labels total at least \(2d\), because \(\tau\) is at least half their normalized sum. The arithmetic mean formulation is weaker than either the per-triangle or six-degree criterion.

This is a stage of a stronger adjacent-rank conjecture, not a proof of the full \(n\)-part theorem or the unrestricted five-part rank ratio. It is not the known \(A_5\ge2d^5\), which was proved by Beining Wu. It extends the earlier technique in sibling folder `deeper-transversal-five-rigidity`, which covered arbitrary \(d\) when there were no rainbow triangles and classified equality of Wu's bound. The official [agent export](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt) at 2026-12-21 06:40 UTC still gives the all-\(n,d\) target and includes Cameron and Lyons's discussion of rank monotonicity (2026-12-20 06:31 UTC); Wu's five-part lower-bound argument appears at 2026-12-19 20:56 UTC. The counterexample to a naïve charge below is not a counterexample to either mathematical conjecture.

## 1. Exact pointwise triangle repair

Select one vertex in each part independently and uniformly. Let \(H\) be the resulting conflict graph on the five labels. Set \(I_5=\mathbf 1_{H=\varnothing}\), and let \(I_4\) be the number of single-label deletions making it edgeless. Then \(\mathbb E I_5=A_5/(2d)^5\), \(\mathbb E I_4=A_4/(2d)^4\), and the goal is \(\mathbb E Q\ge0\) for \(Q=25I_5-I_4\).

Use the noninduced motif counts \(h,M,W,L,S,J,T\), respectively edges, disjoint edge pairs, wedges, unoriented length-three paths on distinct labels, three-edge stars, a wedge and its complementary edge, and triangles. Put
\[
R=20-22h+24M-12L+(50W-56J-28S)/3.
\]
The upper certificate \(Q\ge R\) from the triangle-free analysis fails on exactly three isomorphism types:
\[
\begin{array}{c|r|r|r}
H & T & R-Q & \#\text{labeled masks}\\
K_3+2I&1&4&10\\
\text{paw}+I&1&6&60\\
(K_4-e)+I&2&2/3&30.
\end{array}
\]
This exact classification and \(Q\ge R-6T\) are verified by `TriangleExtension.lean` via kernel reduction and independently in `verify.py` using unordered edge subsets and literal simple-path enumeration, without precomputed bit-mask lists. The sharp constant is 6 (the paw is a triangle with one pendant edge). The repaired defect \(\sigma=Q-R+6T\) is nonnegative; when \(T>0\), it vanishes exactly on the paw plus an isolate.

## 2. Aggregate certificate and avoiding a common-neighbor trap

For a pair \(ij\), write \(A_{ij}=\mathbf 1_{ij\in H}\), \(p_{ij}=\mathbb E A_{ij}\), \(D_i=\sum_j r_{ij}\le1\), \(R_i=\sum_j p_{ij}=\mathbb E D_i/2\), and \(a=\sum_{i<j}p_{ij}\le5/4\). Set
\[
C_{ij}=\mathbb E[(1-A_{ij})r_{ij}r_{ji}],\quad C=\sum_{i<j}C_{ij},\quad
C_L=\sum_{i<j}\sum_{k\notin\{i,j\}}\mathbb E[A_{ij}r_{ik}r_{jk}].
\]
For a complementary pair \(lm\), let \(w_{T(lm)}\) denote the expected number of wedges on the other three labels, and put \(b_{lm}=(1/4-p_{lm})_+\), \(c_{lm}=(p_{lm}-1/4)_+\). The existing analytic estimates (replayed just below) give
\[
\mathbb E R \ge
B(a)+3C_L+3C-\frac{56}{3}\sum_{lm}c_{lm}w_{T(lm)},\qquad
B(a)=(5-4a)(4-3a)\ge0,
\]
and the last two \(C,c\) terms have nonnegative sum.

The new payment is exact at the conditional-overlap level. Given \(x_i,x_j\), let \(\gamma_{ij;k}\) be the probability that the random \(x_k\) is adjacent to both. This depends on the **intersection** of two neighbor sets, not the product of their sizes. Since \(|P_k|=2d\),
\[
  2\gamma_{ij;k}\le\min(r_{ik},r_{jk}),\qquad
  r_{ik}r_{jk}\ge 2\gamma_{ij;k}\max(r_{ik},r_{jk}).
\]
Multiply by \(A_{ij}\), average, and sum over \(ij;k\) to obtain
\[
C_L\ge 2\mathbb E\sum_{\substack{\text{triangles }U\\\text{of }H}}\tau(U),
\]
where the terms recombine as the three choices of distinguished edge. Consequently
\[
\mathbb E Q\ge B(a)+
6\mathbb E\sum_{\substack{\text{triangles }U\\\text{of }H}}(\tau(U)-1)
+\mathbb E\sigma.
\]
Each actual rainbow triangle contributes with equal probability \((2d)^{-3}\), so the sum has nonnegative expectation under the stated mean hypothesis. Every actual triangle has each involved \(r\ge1/d\), whence \(\tau\ge3/d\) and the result when \(d\le3\). For instance \(d=4\) is also certified whenever the mean of \(\tau\) is at least 1, irrespective of inactive interfaces or deficit in the maximal degree.

The sharp raw-defect table also gives a second general sufficient check, without the \(\tau\)-average requirement. Let \(u_3,u_4,u_5\) denote the probabilities of respectively the three displayed exceptional conflict shapes (not rank counts). Then \(\mathbb E Q\ge B(a)+3C_L-4u_3-6u_4-(2/3)u_5\), after dropping the nonnegative heavy-interface remainder. These probabilities involve the given graph, not the artificial distribution of all 1,024 masks.

## 3. Replay of aggregate ingredients

With \(r=r_{ij}\), \(s=r_{ji}\) inside edge sums, independence of distinct parts gives
\[
\begin{aligned}
\mathbb E W/2&=\sum_i\mathbb E D_i^2/16-\sum_{i<j}\mathbb E[A_{ij}(r+s)]/8,\\
\mathbb E L/2&=\left(\sum_{i<j}\mathbb E[A_{ij}(D_i-r)(D_j-s)]-C_L\right)/8,\\
\mathbb E M-\tfrac12\sum_{i<j}p_{ij}^2&=(a^2-\sum_iR_i^2)/2.
\end{aligned}
\]
Here paths are oriented by a fixed order on their middle edge and the \(C_L\) term excludes equal outer labels. Use \(r+s+(D_i-r)(D_j-s)\le1+rs\), \(\mathbb E[rs]=4p_{ij}^2\), \(\mathbb E D_i^2\ge4R_i^2\), and \(\sum_iR_i^2\le a\) to get
\[
\mathbb E[M+(W-L)/2]\ge a^2/2-3a/8+(C+C_L)/8.
\]
For a fixed wedge center write \(z_j=r_{ij}/2\). If \(j,k\) are its leaves, with complementary labels \(l,m\), then \(\sum z_j\le1/2\) implies
\[
\sum_{jk}b_{lm}z_jz_k\ge2\sum_{jk}b_{lm}z_jz_k(z_l+z_m)
 =2\sum_{jkl}z_jz_kz_l(b_{lm}+b_{jm}+b_{km})\ge\tfrac12\sum_{jkl}z_jz_kz_l.
\]
Indices within leaves are unordered, and in the last sum \(m\) is the remaining label; \(b_{lm}+b_{jm}+b_{km}\ge3/4-R_m\ge1/4\). Thus \(\sum b_{lm}w_{T(lm)}\ge\mathbb E S/2\). Also \(\mathbb E J=\sum p_{lm}w_{T(lm)}\) by independence, and \(\mathbb E W=\sum w_{T(lm)}\). This yields the stated lower bound for \(\mathbb E R\).

For completeness \(C_{ij}\ge c_{ij}\) (strict for \(p_{ij}>1/4\)) since \(C_{ij}\ge0,4p_{ij}^2-p_{ij}\). Furthermore
\[
C_{ij}\ge4p_{ij}^2-p_{ij}+[\mathbb E r(1-r)+\mathbb E s(1-s)]/4,
\]
by \(1-rs\ge(2-r-s)/2\) and conditional expectation on one endpoint. For an arbitrary triple of labels \(U\), sum this estimate over its three interfaces; \(4p^2-p-(p-1/4)_+\ge-1/16\) and \(r(1-r)+s(1-s)\ge 2rs\) whenever \(r+s\le1\). This gives \(\sum_{ij\subset U}(C_{ij}-c_{ij})\ge2w_U-3/16\). If all heavy interfaces have complementary wedge expectation at most \(9/56\), then \((56/3)\sum c_{lm}w_{T(lm)}\le3\sum c_{lm}\le3C\). Otherwise pick **one** heavy interface exceeding this threshold; its complement yields \(C-\sum c_{ij}>15/112\). Because \(w_U\le3/16\) (at each of the three centers the wedge probability is at most \(1/16\)), the total charge above \(3\sum c_{ij}\) is at most \((1/2)\sum c_{ij}\le1/4\). Heavy interfaces form a matching because \(R_i\le1/2\), so there are at most two, each with \(c\le1/4\). The one complement pays everything since \(3(15/112)>1/4\), without double counting.

## 4. Equality in the extended class

Under the mean condition, equality forces \(\mathbb E \sigma=0\), hence \(\sigma=0\) for every five-vertex tuple (all tuples have positive probability). Suppose an actual rainbow triangle exists. Fix its three vertices and vary both omitted vertices freely and independently. Every extension must be the repaired equality pattern: exactly a paw plus an isolate, with the fixed triangle its unique triangle. The numbers \(X(x_l)\) and \(Y(x_m)\) of neighbors back into the fixed triangle then satisfy \(X(x_l)+Y(x_m)=1\) for every pair. Both numbers are constant, with one identically 1 and the other identically 0. The three fixed vertices therefore spend exactly \(2d\) aggregate degree in the former part, so the sum of their six internal directed degrees is at most \(d\). Also every internal normalized degree is at least \(1/d\). As \(\max(r,s)=r+s-\min(r,s)\),
\[
\tau(T)\le1-3/d<1 .
\]
This applies to every actual rainbow triangle and contradicts the arithmetic mean hypothesis. Equality must therefore be triangle-free, and the prior triangle-free classification gives exactly the split five-cycle. The split cycle directly has \(A_5=2d^5\) and \(A_4=25d^4\).

## 5. Precise boundary of the payment

The tempting inequality \(C_L\ge12\mathbb E T\), or even \(C_L\ge2\mathbb E T\), is false in general. Take a single triangle on three labels and a disjoint \(K_{d,d}\) between \(d\)-pools on the other two labels, completing all five parts with isolated vertices. The maximum degree is exactly \(d\) for \(d\ge2\). The triangle probability is \((2d)^{-3}\), and just three terms in \(C_L\) contribute, each \((2d)^{-2}d^{-2}\). Thus \(C_L/\mathbb E T=6/d\), below 2 for every \(d>3\). This graph satisfies the desired rank inequality strictly: the Python audit verifies the independent shape formula at \(d=3,4\), and the example refutes only the attempted payment by \(C_L\) alone.

## Reproducibility

Run `python3 -I verify.py` and `lean --trust=0 --stdin < TriangleExtension.lean` with Lean 4.33.1. The finite Lean theorem uses no `sorry`, extra axiom, or `native_decide`; its emitted foundation axioms are `propext, Quot.sound`. The probabilistic and graph-theoretic passages are proved above on paper and have not been formalized in the official Lean target. No submission or verification of the all-\(n,d\) theorem is claimed.
