# Signed matching expansion for independent transversals

Restricted stage for [the independent transversal count](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt), not a full official solution. The graph is partitioned into $n$ parts of size $2d$. Optionally delete vertices and partition survivors into separated bipartite fragments (no edge between distinct fragments), each with two independent shores.

Let $a_{ij},b_{ij}$ denote the surviving sizes for part $i$ and fragment $j$. Write
$$
\mu_i=\sum_j(a_{ij}+b_{ij})/2>0,\qquad
u_{ij}=(a_{ij}-b_{ij})/(2\mu_i).
$$
Let $\tau$ be the minimum number of fragments that touch all parts. Independently choose a fair sign $\epsilon_j$ for each fragment. The compatible choices use survivors on the chosen shores, so are independent in the original graph; conditional on signs their number is $\prod_i\mu_i\prod_i(1+\sum_j u_{ij}\epsilon_j)$. A survivor transversal meeting $K$ fragments and using only one shore in each is counted with probability $2^{-K}\le2^{-\tau}$, and all other transversals with probability zero. Hence
$$
N\ge 2^\tau\left(\prod_i\mu_i\right)\mathbb E\left[\prod_i(1+\sum_j u_{ij}\epsilon_j)\right].
$$
When each column's nonzero $u$ values all have the same sign, flip that fair sign if needed. All surviving parity monomials then have nonnegative coefficients, so the expectation is at least one for arbitrary supports.

If each fragment touches at most three parts, every surviving nonconstant sign is used by exactly two rows, and disjoint pairs cannot use the same sign (that would require four parts). Consequently the expectation is the weighted matching sum $Z(S)=\sum_M\prod_{ik\in M} w_{ik}$ on the full row set, where $w_{ik}=\sum_j u_{ij}u_{kj}$; equivalently use the same definition for any subset $S$. For $0<r\le1$, assume $\sum_{k\ne i}\max(0,-w_{ik})\le r(1-r)$ for each row. Then $Z(S)\ge r Z(S\setminus i)>0$ by induction from $Z(\varnothing)=1$. Indeed
$$
Z(S)=Z(S\setminus i)+\sum_{k\in S\setminus i}w_{ik}Z(S\setminus\{i,k\}).
$$
The smaller-set inductive ratio gives $0< Z(S\setminus\{i,k\})\le Z(S\setminus i)/r$. Discard positive-weight summands; multiplication by a negative weight reverses the ratio inequality, bounding the negative part below by $-Z(S\setminus i)\sum_{w_{ik}<0}|w_{ik}|/r$. This proves the stated ratio. Iterating yields $N\ge 2^\tau r^n\prod_i\mu_i$ even with mixed signs.

## A connected example outside the preceding certificates on the exhibited fragment partition

Let $m\ge2$, $n=3m$, $d=20$. Each pair of biased rows $r_i,s_i$ touches $A_i,B_i$. Their shore splits are both $(19,1)$ in $A_i$, and $(19,1),(1,19)$ in $B_i$. Wire row $t_i$ touches $B_i,A_{i+1}$ cyclically with $(10,10)$ in each. Each row has 40 vertices. Each fragment has 60 vertices with shore totals $(48,12)$ for $A$, and $(30,30)$ for $B$.

In each fragment designate two distinct left wire vertices as outgoing and incoming. Choose an alternating path over all right vertices and first as many left vertices, with outgoing last in the left order. Join leftover left vertices round-robin to right vertices. This is connected, the outgoing vertex is a leaf, and the degree is at most five initially. In $A_0$ raise the first right vertex's degree to 20 by adding unused edges to left vertices other than the two designated bridge endpoints; there are enough eligible vertices and their degrees remain below 20. Connect the fragments in order $A_0,B_0,A_1,B_1,\ldots$ by joining each outgoing vertex to the next incoming one. Ends are distinct and low-degree, so the connected graph has maximum degree exactly 20. Delete only the outgoing endpoints for the used bridges; every fragment remains connected, separated from the rest, and of order 59 or 60.

Each wire row loses at most two vertices, hence $\mu_{\rm wire}\ge19$, and $|u|$ in each wire cell is at most $1/38$. Other rows have $\mu=20$ with biased cell magnitude $9/20$. The covariance of the two biased rows in each pair cancels between its two fragments; any negative weight therefore joins a wire row to a biased row. There are at most four such interactions per row, each of magnitude at most $(9/20)/38$, giving negative sum at most $9/190<19/400$. Each fragment touches just three rows, so $\tau\ge m$ (the $B_i$ cover all parts). With $r=19/20$, the bound gives $N/d^n\ge[2(19/20)^4]^m>2$.

The earlier distinct-component test does not apply to these fragments, which have more than $2d$ points. On these specific shores the earlier geometric-mean certificate before Jensen is at most $[16\cdot19/20^2]^m d^n$: two biased rows per triple have $g_i\le2\sqrt{19}$, the wire row has $g_i\le20$, and $2^K\le4^m$. This is not a negative claim about other partitions.

Python checks the $m=2,3,4$ graphs, moment counts and negative budget, with 696,528,021 exact single-shore selections for $m=2$. Two split-order Python checks give 3,700,346,378 transversals in its original graph versus the required 128,000,000. Lean verifies eight finite coefficient, count or scalar claims; the general matching argument and graph family are paper proofs. There is no claim of OMA verification.
