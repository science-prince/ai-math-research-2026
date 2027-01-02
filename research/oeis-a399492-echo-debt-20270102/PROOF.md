# Forced interior holes in the A399492 echo walk

Let \(a_0=0,a_1=1\), and let \(a_i\) be the step-echo sequence
[OEIS A399492](https://oeis.org/A399492). Thus its gaps
\(g_i=a_i-a_{i-1}\), \(i\ge1\), obey
\[
 g_{i+1}=1+\#\{(p,q):0\le p<q\le i,\ a_q-a_p=g_i\}.
\]
Paul Agyemang's lower bound, recorded by the OEIS and credited in the
[official first reduction](https://github.com/lefttosolve2/open-math-agents/blob/219ca664b1c19b59e01620ed2e064bf534645fe1/reductions/oeis-a399492.R1.lean),
is \((\sqrt2/3)(n-1)^{3/2}\) for \(a_n\).
The official second-moment and first-successor reductions concern the
open upper bound. We improve the **lower coefficient**, not the upper
bound, and make no priority claim beyond the cited sources.

## Single-scale result

[The multiscale refinement](MULTISCALE.md) gives a further improvement
by summing the hole charge across all weight cutoffs. This file preserves
the original single-scale proof and the shared interior-hole lemma.

For every \(r\ge1\) and every \(N\ge1792\), the following holds:
\[
 \boxed{\quad
 a_{r+N}-a_{r-1}\ \ge\
        \frac{5}{4\sqrt7}\,N^{3/2}-\frac{5}{64}N .
 \quad}
\]
In particular
\(\liminf_{n\to\infty}a_n/n^{3/2}\ge5/(4\sqrt7)\approx0.472456\),
strictly above \(\sqrt2/3\approx0.471405\).
The mechanism holds in **every consecutive block**, not just in the
initial prefix. This statement does not settle \(a_n=O(n^{3/2})\).

## Two constraints on an echo-walk block

Consider the \(N\) consecutive directed edges
\((g_i,g_{i+1})\), \(r\le i<r+N\). Write \(E\) for their set.
For any source \(d\) their destinations appear in strictly increasing
order: between repeated queries \(d\) the counted collection of original
pairs only grows, and it has acquired at least the new occurrence of
the adjacent pair at distance \(d\). In particular the edges are
distinct.

At the \(q\)-th departure from \(d\) within this block, its destination
is at least
\[
 1+q+\#\{\text{earlier block edges }(x,y)\text{ with }x+y=d\}.
 \tag{1}
\]
The \(q\) earlier-or-current occurrences of source \(d\) count
distinct one-step pairs. Each earlier edge of sum \(d\) counts a
distinct two-step span of length \(d\), already available by that
query. The two types of pairs are disjoint. No information about
longer spans is needed here.

## Interior-hole lemma

For an integer \(t\ge60\) put \(s=\lfloor t/15\rfloor\),
\(K=\lfloor2t/3\rfloor\). At least
\[
   \frac{(s-2)(s-3)}2
   \tag{2}
\]
ordered pairs of positive integers \(x+y\le K\) are missing from \(E\).
The proof only uses the two walk constraints above, so it also applies
to any finite directed walk satisfying them, however its vertices
were generated.

Let \(M\) be the number of these missing pairs. Set
\[
 I=[\lceil t/15\rceil,\lfloor3t/10\rfloor]\cap\mathbb Z,\quad
 q=\lfloor3t/10\rfloor+1,\quad
 y=s-3,\quad m=\lfloor2t/15\rfloor,\quad \ell=s-2.
\]
All pairs \((d,b)\) with \(d\in I,\ b\le q+y\) are in the
interior \(d+b\le K\). A row that never reaches \(q\) departures
misses at least \(y+1\) such pairs. If fewer than \(m+\ell\) rows
reach \(q\), there are at least \(|I|-m-\ell+1\) such rows.
This number is at least \(t/30+2\), hence at least \(\ell/2\);
their missing pairs already imply (2).

Otherwise cut the walk just after the \(m\)-th row of \(I\)
reaches its \(q\)-th departure. Let \(I_E\) be these \(m\) early
rows and \(I_L\) any \(\ell\) distinct later rows that will reach
\(q\). Let \(M_E,M_L\) denote the interior holes in those two
disjoint row sets.

For \(d\in I_L\), consider \(1\le j\le y\), \(x=d-j>0\).
Every potential edge \((e,x)\) with \(e\in I_E\) lies in the
interior. If it is present, it is among the first \(q\) departures
from \(e\), because its destination \(x<q\) and each smaller
positive destination occurs at most once. Thus this edge is before
the cut. Mark a vertex \(x\) bad if at least \(m-y\) of these
early-row edges into \(x\) are missing. The number of bad vertices
among the candidates is at most \(M_E/(m-y)\).
At every other candidate \(x\), at least \(y+1\) incoming edges
have already occurred. A directed walk has incoming/outgoing
imbalance at most one at a vertex in any prefix, so at least
\(y\) departures from \(x\) have already occurred. If \((x,j)\)
is in \(E\), it is among those departures, since its destination
is at most \(y\) and departures are increasing.

For each late row \(d\), let \(P_d\) count the resulting earlier
present edges \((d-j,j)\) from nonbad vertices. All these edges
have sum \(d\); cases of an absent \((d-j,j)\) are interior holes,
distinct across \((d,j)\). Consequently
\[
 \sum_{d\in I_L}P_d\ \ge\
       \ell y-\frac{\ell}{m-y}M_E-M .
 \tag{3}
\]
By (1), the \(q\)-th successor at \(d\) is at least \(q+1+P_d\).
Thus among the first \(q+P_d\) possible destinations there are
at most \(q-1\) present, and in particular at least \(P_d\)
missing. As \(P_d\le y\), these are all interior.
Summing gives \(M_L\ge\sum P_d\). Combining with (3) and
\(M\ge M_E+M_L\) yields
\[
 2M\ge \ell y+\Big(1-\frac{\ell}{m-y}\Big)M_E\ge \ell y .
\]
Here \(m-y\ge s+3>\ell\). This proves (2).

## From holes to the coefficient

In the triangle \(x+y\le t\), there are \(t(t-1)/2\) edges
of total weight \((t^3-t)/3\), where weight means \(x+y\).
Every absent edge there costs us a replacement of weight at least
\(t+1\). This gives the valid bound for any \(t\), even when the
triangle has more than \(N\) entries:
\[
 \sum_{(x,y)\in E}(x+y)\ge
 \frac{t^3-t}{3}+\Big(N-\frac{t(t-1)}2\Big)(t+1)
 +\Big(t+1-\lfloor2t/3\rfloor\Big)\frac{(s-2)(s-3)}2.
 \tag{4}
\]
To see the sign explicitly, the number of actual edges outside
the triangle is \(N-t(t-1)/2\) **plus** its number of missing
edges. Thus (4) follows by charging each missing interior edge
at least \(t+1-\lfloor2t/3\rfloor\) against its replacement.

For \(t\ge60\), the extra term is at least
\(t^3/1350-7t^2/90+2t\), from
\(s-2\ge t/15-3,\ s-3\ge t/15-4\).
Put \(t_*=(15/(4\sqrt7))\sqrt N\), and \(t=\lfloor t_*\rfloor\);
then \(N\ge1792\) ensures \(t\ge60\).
Writing \(F(u)=Nu-(112/675)u^3\), (4) now implies
\[
 \sum_{(x,y)\in E}(x+y)\ \ge\ F(t)+N-\frac7{90}t^2 .
\]
Since \(F(t)\ge F(t_*)-N\), \(F(t_*)=2Nt_*/3\),
and \(7t_*^2/90=5N/32\), the right-hand side is at least
\((2/3)Nt_*-5N/32\). The sum weights exactly twice the
local gap sum except for the two end gaps, whose coefficients are
only one. Hence half of this bound is a valid lower bound
for \(\sum_{i=r}^{r+N}g_i=a_{r+N}-a_{r-1}\), as claimed.

## Reproduction

`python3 echo_debt_audit.py` recomputes the original recurrence by
two pointers, validates debt and strict successor transitions, and
checks the integer block theorem. It also constructs nine synthetic
debt-compatible walks that reach the cutoff branch, independently of
what happens in the finite actual prefix. `node replay_echo_debt.js`
instead counts differences with a membership set and independently
checks the retained edge weights, the floor bounds, and the final
coefficient by exact integer squaring. The two basic gap streams
have the same digest. These are checks, not the all-order proof above.
