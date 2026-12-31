# The exact global factor for one strict-record run: 65

**Additional paper stage.** This concerns consecutive *actual* strict records, not adjacency alone. It does not bound resets between successive record runs, bound permanent omissions from above, or settle the permutation conjecture.

In [the public A082607 agent brief](https://lefttosolve.com/p/oeis-a082607/agent.txt), @vavo's 2026-12-26 07:21 and 07:22 UTC notes identify a reflected quadratic ray for consecutive strict records and give a loose bound of 169 times the first term of the run. Their [local Lean research](https://github.com/vavo/open-math-agents-submissions/tree/b71c9c707f94ffc5ca3b17a2e195adef41719ab8/research/oeis-a082607-2803) is not an artifact of this archive. Below we recall and verify the relevant arithmetic, improve the starting-root estimate, and determine the sharp global factor. This proof starts with the exact IsA082607 rule on the upstream statement pinned in [paper-notes.md](paper-notes.md).

## 1. Exact ray for a run

A strict record exceeds every earlier term. A run is a block of consecutive sequence indices at each of which the term is a strict record; index 0 is a record by vacuity. Suppose a run starts at \(q\), and has at least one more record. Let \(0\le r<q\) be the smallest root of \(-1\bmod q\) and set \(c=(r^2+1)/q\). Such a root exists because \(q\) is admissible; the case \(q=1\) allows \(r=0\). The smallest neighbor of \(q\) above \(q\) arises at the smallest root \(s\ge q\), namely \(q+r\): \(y>q\) is equivalent to \((s^2+1)/q>q\), which for integer \(s\ge0\) is equivalent to \(s\ge q\). Every neighbor above \(q\) is fresh because \(q\) was a record. As the next term is assumed to be a record, greediness therefore forces the next term \(q+2r+c\).

For three consecutive records \(x<y<z\) write \(xy=s^2+1\). Here \(s<y\). A root \(s<t<y\) modulo \(y\) would give a fresh neighbor \(w=(t^2+1)/y\in(x,y)\), impossible when \(z\) is a record: all terms before \(y\) were at most \(x\). Thus \(s\) is the largest reduced root. Reflection \(t\mapsto y-t\) shows the smallest root \(\ge y\) is \(2y-s\), and the fresh minimum above \(y\) is \(z=x+4y-4s\). This is the earlier record-ray identity.

It follows by induction that each term with offset \(j\) in the run, from \(j=0\), is
\[
x_j=q+2rj+cj^2,\qquad u_j=r+cj,\qquad cx_j=u_j^2+1.
\]
Indeed \(x_jx_{j+1}=(x_j+u_j)^2+1\) and applying the identity gives \(x_{j+2}=x_j+4u_j+4c\). Also \(x_{j+1}\le(\sqrt{x_j}+\sqrt c)^2\) because \(u_j\le\sqrt{c x_j}\). Hence the square root increases by at most \(\sqrt c\) per step.

## 2. Why a large record with two root pairs must end the run

If \(y=x_j>4q\) has a reduced root pair other than the pair from its incoming edge, choose the larger root \(t\) in that pair. It gives \(w=(t^2+1)/y\in(y/4,y)\), different from \(x_{j-1}\). If another strict record followed \(y\), greediness would force \(w\) to have occurred earlier. As \(w>q\), all earlier terms up through \(q\) are too small, so \(w=x_i\) for some \(i\le j-2\) in the same run. Put \(u=u_i,\ v=u_j\). Here \(u\ge1,\ v-u\ge2c\), and \(y<4w\) gives \(v^2<4u^2+3\), hence \(v\le2u\). Then
\[
c^2(wy-1)=(uv+1)^2+(v-u)^2-c^2,
\]
strictly between \((uv+1)^2\) and \((uv+2)^2\), because the remainder is positive and at most \(u^2<2uv+3\). But \(wy-1=t^2\), contradiction. Thus any \(x_j>4q\) with two root pairs is the last record of this run.

A root class of \(P(j)=q+2rj+cj^2\) modulo 5 is always simple. If \(5\nmid c\), its discriminant is \(-4\equiv1\bmod5\); if \(5\mid c\), it is a nonconstant linear polynomial modulo 5 since \(r^2\equiv-1\bmod5\). In any ten consecutive integer offsets there are two representatives \(j,j+5\) of a simple root class; \(P(j+5)\equiv P(j)+5P'(j)\bmod25\), so not both are divisible by 25. Thus one \(x_j\) in any such ten indices is divisible by 5 exactly once. If this \(x_j>10\), CRT supplies at least two root pairs: there are two roots modulo 5, and at least the distinct pair \(\pm s\) modulo \(x_j/5>2\) (a square root of \(-1\) is a unit). Both observations follow the earlier @vavo argument.

## 3. Improved and sharp bound

For \(q\ge5\), we have \(c\le q/4\), not merely \(c\le q\). If \(q\) is odd, reflection gives \(r\le(q-1)/2\), so \(r^2+1\le q^2/4\). If \(q\) is even, \(r\le q/2\); equality would imply \(q/2\mid1\) from \(q\mid r^2+1\) and hence \(q=2\). Thus \(r\le q/2-1\) and again \(r^2+1\le q^2/4\).

If no record of the run exceeds \(4q\), the claim is immediate (and an infinite increasing run bounded by \(4q\) is impossible). Otherwise let \(j_0\) be the first offset with \(x_{j_0}>4q\). The last offset is at most \(j_0+9\): a run lasting beyond that would contain the whole ten-index segment from \(j_0\), where the argument just given forces a term above \(4q\ge20\) with two root pairs. Therefore for the last term,
\[
\sqrt{x_{\mathrm{last}}}\le \sqrt{x_{j_0-1}}+10\sqrt c
\le 2\sqrt q+5\sqrt q=7\sqrt q,
\qquad x_{\mathrm{last}}\le49q .
\]

The only admissible starting values below 5 are 1 and 2 (no roots modulo 3 or 4). A direct and a root-first independent greedy replay both give
\[
1,2,5,10,17,26,37,50,65,34.
\]
The first nine values are consecutive strict records; 34 breaks the run. Injectivity makes these the only occurrences of 1 and 2. Thus the sharp global ratio of last to first term of any consecutive strict-record run is **65**, attained by the initial run. For every run starting at \(q\ge5\) the uniform ratio is at most **49**. The finite calculations in [audit.py](audit.py) check the exact prefix and sample modulus windows; the all-\(q\) argument above is paper-only. No crossing-between-runs control follows from this bound.
