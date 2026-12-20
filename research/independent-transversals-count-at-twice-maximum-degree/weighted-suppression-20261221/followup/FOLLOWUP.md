# Follow-up: longer paths and the binary-profile obstruction
**2026-12-20 UTC.** This is separate from the staged checkpoint. The general theorem and the unrestricted effective-mass lemma remain open. The numerical counts below are exploratory only.

## 1. A rigorous effective-mass lemma for binary outside profiles

For the four-part chain L--U--V--R, keep the main checkpoint definitions. Normalize part measures to $2$, so $\int$ means $d^{-1}$ times the sum over a part, degrees are in units of $d$, and the effective mass means
$$
 M_z=\int_L\!\int_R z(x,y),\qquad z(x,y)=(1-C(x,y))_+.
$$
Here $C$ is the conditional path count through $U,V$ divided by $d^2$. With $A=\int_L\alpha_x$ and $B=\int_R\beta_y$, the previous row-column theorem gives $M_z\le\min(A,B)$. Thus only $A,B>1$ needs work. Assume all $\alpha_x,\beta_y\in\{0,1\}$.

If either $\alpha_x=0$ or $\beta_y=0$, then $C(x,y)\ge1$: expose the internal part adjacent to the other endpoint (available mass at least 1) and then the unchecked internal part (available mass at least 1). Therefore only two active endpoints can contribute. For $\alpha_x=\beta_y=1$, the product of the two endpoint-conditioned internal masses before the $U,V$ constraints is $1$, so $z(x,y)$ is exactly the weighted internal conflict retained under the two endpoint choices.

For $u\in U,v\in V$, let $r(u)=\int_{x\in L}w(x,u)$, $s(v)=\int_{y\in R}w(v,y)$, $K(u)=1-r(u)$, and $H(v)=1-s(v)$. Inactive endpoint rows have zero total weight. Hence
$$
 M_z=\int_{u,v}w(u,v)(A-r(u))(B-s(v)),
 \quad \eta=\int K=2-A,\quad\theta=\int H=2-B .
$$
Both $\eta,\theta\in[0,1]$. The internal row/column degrees are at most $K,H$. In particular $\int_{u,v} w\le\min(\eta,\theta)$, $\int_{u,v} wK\le\int K^2\le\eta$, and similarly $\int_{u,v}wH\le\theta$. The weight bound $w\le1$ also gives $\int_{u,v}wKH\le\eta\theta$. Expanding $(A-r)(B-s)=(1-\eta+K)(1-\theta+H)$ yields
$$
\begin{aligned}
 M_z &\le (1-\eta)(1-\theta)\min(\eta,\theta)
       +(1-\theta)\eta+(1-\eta)\theta+\eta\theta\\
     &\le (1-\eta)(1-\theta)+1-(1-\eta)(1-\theta)=1.
\end{aligned}
$$
This is an actual paper proof under the binary profile assumption.

## 2. Unweighted d=2 also satisfies the effective-mass bound

For an unweighted chain with $d=2$, if either outside mass is at most 1, apply the old row/column theorem. If both exterior arms are heavy, each uses at least 5 edges; the middle uses at most $3$ edges by the width-4 degree capacity $8$ of either internal part.

* If the middle uses at most 2 edges ($E\le1/2$), $z>0$ can occur only for $\alpha=\beta=1$: when either is at most $1/2$, $C\ge(2-\alpha)(2-\beta)-E\ge(3/2)\cdot1-1/2=1$. Remove the half-active outside rows' edges. For the remaining full/full rows neither the conditional count nor their deficits change; all other deficits were zero. The binary-profile lemma then applies.
* If the middle uses 3 edges, both outside arms use exactly 5 edges and each endpoint has degree profile either $(2,2,1,0)$ or $(2,1,1,1)$. The same bound on $C$ gives a deficit at most $3/4$ for full/full, $1/4$ for full/half, and zero when neither is full or one endpoint is inactive. The resulting normalized bounds for the three possible profile pairs are $1,13/16,9/16$, respectively: each endpoint pair's contribution is divided by $d^2=4$.

**Consequence.** Three consecutive internal degree-two parts on a path with distinct outer endpoints can be suppressed when their incident path weights are unweighted and $d=2$. If both middle edge masses are at most 1, use the balanced singleton suppression on the middle part and then the universal double suppression (or use leaves if the new edge vanishes). Otherwise one middle edge is heavy and the other is light. For example if the first middle edge is heavy, the first outside mass is less than 1. Suppress the last two internal parts, obtaining effective mass at most 1 by the theorem just proved; the first internal part now has two light arms and can also be suppressed (or is a leaf if the new edge vanishes). The mirror case is identical. This is a weighted *output* reduction, not a claim for arbitrary fractional $d=2$ input or arbitrary path lengths.

## 3. Exact counterexample to binary extremal compression

Binary profiles are not valid maximizers for the unrestricted effective-mass problem, even holding the inner and right arms fixed and preserving every left column degree. Here is a complete unweighted $d=4$ witness; the binary comparison even allows fractional entries.

Take parts $L,U,V,R$ with 8 vertices each. In $U$ name two values $c_1,c_2$, four designated good values $g_1,\ldots,g_4$, and two spare values. Let $J\subset V$ have 2 vertices.

* Middle arm: exactly the $K_{2,2}$ on $\{c_1,c_2\},J$, no other edges.
* Right arm: six active $R$-vertices, each joined to four cyclically consecutive vertices of the six-element $V\setminus J$; the last two $R$-vertices are inactive. Thus every $V\setminus J$ vertex has right degree $4$, and every $J$ vertex right degree $0$.
* Left arm: four $L$-vertices each joined to $g_1,\dots,g_4$; two each joined to $c_1,c_2$; two inactive. All degrees in the three-arm path are $\le4$. Both exterior masses exceed $1$.

For any active right choice the compatible set in $V$ has size 4 and contains $J$. An available good or spare $U$-vertex extends to 4 choices, and an available $c$-vertex to 2. A full good left row leaves two $c$'s and two spares, giving raw path count 12, or deficit $1-12/16=1/4$. A half row leaves six nonspecial values and gives raw count 24; an inactive row likewise has deficit zero. If the right row is inactive the degree bound guarantees zero deficit. Summing over $x,y$ and dividing by $d^2=16$ for their part measures gives $M_z=6/16=3/8$.

For **any** binary profile left rearrangement with unchanged column totals, including weighted entries in $[0,1]$, there must be exactly five fully active left rows and three inactive rows since total left weight is 20 and each active row has degree 4. Each active row has total weight $k\in[0,2]$ into the $c$'s and weight $4-k$ into the four $g$'s; the spare columns have no weight. For each active right choice its raw path count is $12+2k$, so $z=(4-2k)/16$ (nonnegative). The sum of $k$'s over the five active rows is 4, by the two $c$'s column totals. Consequently **every** such fractional-binary rearrangement has $M_z=6(3/4)/16=9/32 <3/8$. One feasible integral rearrangement has active row sets $\{g_1,g_2,g_3,g_4\}$ twice, $\{c_1,c_2,g_1,g_2\}$, $\{c_1,g_1,g_3,g_4\}$, and $\{c_2,g_2,g_3,g_4\}$.

Thus even a global rearrangement to binary row profiles cannot be presumed to preserve or increase the relevant deficit. This is **not** a counterexample to $M_z\le1$ or the main conjecture: both exact masses here are below 1. Simpler Jensen obstruction: an individual row with $\sum_u a_u/d=\alpha<1$ and some $a_u>\alpha$ cannot be written as a mean of binary-profile rows having entries at most 1, because the probability of a fully active row must be $\alpha$, so every entry of the mean would be at most $\alpha$. The explicit example above goes beyond that pointwise obstruction.

## 4. Boundary against a constant avoidance-ratio argument

Starting with the tight cyclic $n$-part graph, delete one edge $xy$ between the chosen $A$-mode vertex in part $i$ and $B$-mode vertex in part $i+1$. Every extra valid IT uses this edge's endpoint choices as its unique $A\to B$ transition, and can place the unique $B\to A$ at any of the remaining $n-1$ edges. The other choices have $d$ options each. Thus for $n\ge3$ the new count is
$$
 2d^n+(n-1)d^{n-2}.
$$
The count avoiding $x$ is $2d^n-d^{n-1}$, all additional ITs having used $x$. A new outside vertex $z$ with just one neighbor $x$ respects the original $d$-cap, since the deleted edge freed one degree. The fraction of outside-compatible original ITs is $(2d^2-d)/(2d^2+n-1)$, which tends to zero for fixed $d$. This is not itself a count counterexample, but it rules out using a constant uniform-IT survival ratio when analyzing an external blocker.

## 5. Exploratory checks and next handoff

* Matrices were tested with exact integer numerators, not floating phase checks. `check_three_internal.js` checked 41,559 actual rows of independently sampled paths with three internal parts, $d\le7$, denominators $1,4$; no direct suppression-row violation observed. Tests with zero incident root degree were not counted. This is not an exhaustive search and has no proof weight.
* `check_effective_mass.js` checked 38,938 sampled two-internal paths conditioned on both outside masses being heavy, $d\le8$, denominators $1,2,4,10$. Maximum normalized effective mass observed was 0.81, no violation. A biased generator is not evidence of the extremal maximum.
* `check_binary_witness.js` independently computes the integer counts in Section 3 and enumerates all integral binary configurations up to row permutation. The fractional statement follows from the exact linear formula, not enumeration.
* **High-priority open intermediate:** prove or disprove $M_z\le1$ for unrestricted fractional profiles, relying on the actual $C$, not on a convex binary rounding shortcut. A useful bound in the light-middle case with normalized variables $a=\alpha_x,b=\beta_y$ is
  $$
   z(x,y)\le [E_{xy}-(1-a)-(1-b)-(1-a)(1-b)]_+,
   \quad E_{xy}=\int_{u,v}w(u,v)(1-w(x,u))(1-w(v,y)).
  $$
  This keeps triple correlations that the $Eab$ bound discards. The rigorous target $M_z\le1$ would complete the three-internal reduction for arbitrary weighted graphs by eliminating the two central light arms as above or, when one internal mass is heavy, by applying the unrestricted mass bound to the opposite pair and then suppressing the remaining singleton.
* Isolated unbalanced degree-two vertices with heavier surrounding connectivity, and dense quotient cores beyond these local reductions, remain unproved. No official verifier or submission.

