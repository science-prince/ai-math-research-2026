# Wide right strips: exact compressed ranks and density

This extends the exact-front paper in this folder. The recurrence and the
official right fronts \(\{R_k\}\) are as credited there. In particular
\(R_2=28\), \(R_k=v_k(R_{k-1}+1)\), \(v_k=2^k\), and
\(R_k+1\) is the first index above \(v_k\). For notation set \(R_1=6\).

Let \(W_k=R_{k-1}+1\), \(U_k=R_k+W_k=(v_k+1)W_k\). The wide strip
is \(R_k+1,\ldots,U_k\), normally much larger than the period-three
collar proved in the front paper. For integral \(0\le s\le W_k\), let
\[
 H_k(s)=\#\{1\le i\le s:a_{R_k+i}=v_k+1\}.
\]
For real \(s\), use piecewise-linear interpolation between successive
integral arguments. We obtain an exact rank recursion with only a constant
number of queries at each lower level, and a sharp asymptotic formula for
\(H_k(W_k)/W_k\). This is a distribution theorem within a specific strip,
not a global density or a proof of surjectivity.

## 1. Binary strip construction

Every entry in \(R_k,\ldots,U_k\) belongs to \(\{v_k,v_k+1\}\).
Further, all complete runs of \(v_k+1\) have length two in this strip
(the terminal run may be cut in half). At \(k=2\), direct integer
recurrence gives offsets \(0,\ldots,7\) as excesses over \(v_2\):
\[
 0,\ 1,\ 1,\ 0,\ 1,\ 1,\ 0,\ 1.
\]

Induct for \(k\ge3\). Put \(v=v_k,w=v/2,Q=R_{k-1},P=R_{k-2}\),
\(d=D_{k-1}\), and \(R=R_k=v(Q+1)\).
Let \(i=R+j\), \(0\le j<W_k\). If \(a_i=v\), its quotient is
\(Q+1+\lfloor j/v\rfloor\le Q+1+\lfloor Q/v\rfloor\le U_{k-1}\);
the last inequality uses \(Q=w(P+1)\).
Thus its child's excess over \(w\) is the old high bit at the
indicated offset. If \(a_i=v+1\), then the quotient is in \([d+1,Q]\):
\(R\ge(v+1)(d+1)\) because \(Q\ge2d+2\), and
\(i<(v+1)(Q+1)\). Its child therefore equals \(w\).
The child at \(R-1\) also equals \(w\), and the child at \(R\) equals
\(w+1\) since \(a_R=v\) and its quotient is \(Q+1\).

Let \(g_j\) be the old high bit at offset \(1+\lfloor j/v\rfloor\).
The actual child excess \(h_j\) is 1 exactly if \(g_j=1\) and
the previous two tags are zero. The first tag is 1 and the tag just
before it is 0. This follows inductively from
\(a_{R+j}=v+h_{j-1}+h_{j-2}\); as tags are separated by at
least three positions, no denominator outside \(v,v+1\) is entered.
Each tag generates precisely two consecutive high entries, beginning
one index after the tag, unless truncated by the requested prefix.

Between forcing runs there is at least one entire old-low block of
length \(v\). Hence on each forcing run, including a final truncated
run, the tags are \(1,0,0,1,0,0,\ldots\), always starting with 1.
This proves the binary-strip theorem independently of any assertions
about where the first \(v_k+2\) occurs.

## 2. Exact random-access prefix ranks

For integral \(s>0\), write \(s=vq+r\), \(0\le r<v\), and put
\(c=H_{k-1}(q)\). There are \(\lfloor c/2\rfloor\) fully included
old high pairs, each contributing \(\lceil2v/3\rceil\) tags.
An unpaired final high block contributes \(v(c\bmod2)\) forcing
positions, and a partial block contributes \(r b\), where
\(b=H_{k-1}(q+1)-c\) when \(r>0\), \(b=0\) otherwise.
Consequently the total tag count is
\[
 A=\lfloor c/2\rfloor\lceil2v/3\rceil+
       \left\lceil\frac{v(c\bmod2)+r b}{3}\right\rceil.
\]
The rank is \(H_k(s)=2A-\delta\), where \(\delta=1\) exactly
when the final considered input position is a tag.
If \(r>0\), this happens iff \(b=1\) and
\(v(c\bmod2)+r\equiv1\pmod3\).
If \(r=0\), this happens iff the old position \(q\) is high and
the final run length \(v\) (odd \(c\)) or \(2v\) (even \(c\))
is \(1\bmod3\). The old high bit here is \(c-H_{k-1}(q-1)\).

This gives a short exact-integer algorithm. From adjacent queries at one
level the lower queries remain close: a set of arguments of diameter \(B\)
maps to one of diameter at most \(\lceil B/v\rceil+2\), because each
argument only queries its quotient and at most one neighbor. Starting with
one argument, the diameter never exceeds 3 when \(v\ge8\). With
memoization there are at most four distinct arguments per level. The
algorithm uses \(O(k)\) arithmetic operations on integers of \(O(k^2)\)
bits; that is not a bit-complexity claim of \(O(k)\). It never builds
the enormous high-level word. A point value in the strip follows by
differencing two successive rank queries.

## 3. Density and distinct limiting normalized densities

Let \(F_k(s)=v_kH_{k-1}(s/v_k)\), the linear interpolation of the
number of active forcing positions among the first \(s\) inputs.
For integral \(s\), each of the forcing runs contributes one tag
per three positions up to an error of \(2/3\), and there are at
most \(F_k(s)/v_k+1\) such runs. Subtracting the last tag if its
second high output is beyond the prefix gives
\[
 \left|H_k(s)-\frac23F_k(s)\right|\le 2F_k(s)/v_k+3 .
 \tag{1}
\]
Interpolation extends (1) to the reals. In particular, if
\(x\in[1,W_{k-1}]\) and \(v_kx\le W_k\), then
\[
 H_k(v_kx)=\frac{2v_k}{3}H_{k-1}(x)(1+\varepsilon_k),\qquad
 |\varepsilon_k|\le \frac{15}{2v_k}.
 \tag{2}
\]
Here \(H_{k-1}(x)\ge1\), since the first output in the strip is high.

For all sufficiently large \(k\), let \(j=j(k)\) be the smallest
\(j\in[2,k]\) for which \(L=T_k/T_j\le W_k\), and set \(x=W_k/L\).
Then \(1\le x<2^j\). Dividing by each \(v_\ell\) leaves the next
argument within its own strip, since
\(W_\ell=v_{\ell-1}W_{\ell-1}+1\), \(v_\ell=2v_{\ell-1}\).
The short collar at level \(j\) evaluates the terminal rank
exactly as the piecewise-linear function
\[
 \Phi(x)=\lfloor x\rfloor-\lfloor\lfloor x\rfloor/3\rfloor+
 (x-\lfloor x\rfloor)\,[\lfloor x\rfloor+1\not\equiv0\bmod3].
\]
Multiplying (2) for \(\ell=j+1,\ldots,k\), the product of error factors
differs from 1 by \(O(2^{-j})\), as their total absolute error is at most
\(15/(2\cdot 2^j)\). Thus
\[
 \boxed{\quad
   \frac{H_k(W_k)}{W_k}
   =\left(\frac23\right)^{k-j(k)}
     \frac{\Phi(x)}{x}\left(1+O(2^{-j(k)})\right).
 \quad}
\]
The official band proof has \(3T_{k-1}\le R_{k-1}<4T_{k-1}-1\).
It follows that \(3\le 2^kW_k/T_k<4\) and
\(j(k)=\sqrt{2k}+O(1)\). Therefore the high density tends to zero on
the wide strip with the explicit scale
\[
 H_k(W_k)/W_k=\Theta\big((2/3)^{k-\sqrt{2k}}\big).
\]
Nevertheless the early short collar has high density tending to \(2/3\).

The front paper gives \(W_k/T_{k-1}\to\rho_+\) with
\(3<\rho_+<4\). Since \(2/3\le\Phi(x)/x\le1\), the lower and upper
limits of the density normalized by \((2/3)^{k-j(k)}\) are exactly
\(2/3\) and 1. For the upper limit take \(k=j(j+1)/2+1\), so that
\(x\to\rho_+/2\in(1,2)\) and \(\Phi(x)=x\). For the lower limit
take \(k=j(j+1)/2-\lfloor j/2\rfloor\); the minimal \(j(k)\)
is again \(j\) for large \(j\), \(x\to\infty\) and
\(\Phi(x)/x\to2/3\).

## Reproduction and limits

`python3 replay_wide_strip.py` independently expands the forcing word
and verifies it against direct integer recurrence. `node rank_wide_strip.js`
checks the exact compressed rank at **every** prefix of the same five
strips \(k=2,\ldots,6\): 123,332 rank comparisons, up to actual sequence
index 7,756,385. It then computes compressed ranks at selected levels
through \(k=550\), without claiming a direct recurrence scan of those
huge indices. See both raw output logs.

`DyadicTags.lean` locally checks four abstract tag identities used in the
front arguments under Lean 4.33.1 using only `Init.Omega`; its receipt
reports only `propext` and `Quot.sound`. Neither this strip theorem nor
the exact left front is presented as a complete Lean formalization or
original-checker result.
