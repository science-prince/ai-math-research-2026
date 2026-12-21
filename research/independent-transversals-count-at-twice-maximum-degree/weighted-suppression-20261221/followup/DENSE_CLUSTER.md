# Dense-core special case by clustering parts

A separate sufficient case, not a solution of the general dense core. All integrals below are ordinary uniform probabilities on finite independent choice sets.

## General cluster criterion

Partition the original parts into $k\ge1$ clusters $I_1,\ldots,I_k$. Let $N_i$ be the number of independent transversals within cluster $I_i$, suppose $N_i\ge 2d^{|I_i|}$, and independently sample a uniformly random IT within each cluster. Put $p_{ij}=\Pr(\text{these two sampled ITs have a cross conflict})$. If $\sum_{j\ne i}p_{ij}\le1/4$ for every cluster, then
$$
N(G)\ge \frac{k+1}{2^k}\prod_i N_i\ge (k+1)d^n\ge2d^n.
$$
Proof: for a subset $S$ of clusters, let $F(S)$ be its no-cross-conflict probability. Dropping all other constraints involving $j$, the event of an $ij$ violation is independent of the constraints in $S\setminus\{i,j\}$. The union bound gives
$F(S)\ge F(S-i)-\sum_{j\in S-i}p_{ij}F(S-i-j)$.
For $|S|=m$, inductively $F(S)\ge\lambda_m F(S-i)$, where $\lambda_1=1$ and $\lambda_m=1-1/(4\lambda_{m-1})=(m+1)/(2m)$. Positivity and telescoping follow. There is a bijection from assignments of compatible cluster ITs to original ITs, giving the stated count.

## Cover by very dense pairs

Suppose the parts can be paired so that each matched bipartite arm has at least $(28/15)d^2$ edges. Treat each pair as a cluster. Write $E_i=B_i d^2$ for its internal edge count and $b_v$ for a vertex's degree toward its paired part. Then the cluster width and occurrence multiplicities are $N_i=(4-B_i)d^2\ge2d^2$ and $2d-b_v$, respectively. Thus the marginal inclusion probability of any specific vertex in another uniform pair IT is at most $1/d$. Apply the union bound to cross edges, then the degree constraint and the fact that each side has $E_i$ incident edges:
$$
\begin{aligned}
\sum_{j\ne i}p_{ij}
 &\le \frac{\sum_{v\in I_i}(2d-b_v)(d-b_v)}{d N_i}\\
 &\le \frac{2d\,(4d^2-2E_i)}{d N_i}
   = \frac{4(2-B_i)}{4-B_i}
   \le \frac14 .
\end{aligned}
$$
The last inequality is equivalent to $B_i\ge28/15$. The criterion proves $N(G)\ge(k+1)d^n$ for possibly dense interaction graphs, without imposing local no-wedge conditions. This threshold is sufficient, not claimed sharp.

A variant if all vertices have internal paired degree at least $(1-\epsilon)d$: the endpoint inclusion probability in an outside pair is at most $(1+\epsilon)/(2d)$ and each sampled pair has total external degree at most $2\epsilon d$, so $\sum_jp_{ij}\le\epsilon(1+\epsilon)$. Thus this variant meets the criterion for $\epsilon\le(\sqrt2-1)/2$. No numerical proof, general verifier, or novelty claim is implied.

