# Exact compressed ranks at the left dyadic front

[WIDE_LEFT_STRIPS.md](WIDE_LEFT_STRIPS.md) gave a density asymptotic
throughout a wide left strip, leaving exact random access open.
An exact rank recursion is possible after discarding only
\(2v_k\) positions at the far (early) end of that strip:
for \(k\ge4\), use
\[
 L_k^\star=D_{k-1}+1-2v_k-4
\]
positions ending at \(D_k\). Preserve the 10-position verified
\(k=3\) seed, which, read backwards, has low bits
\(1101101101\). As before, a low bit means \(a_n=v_k-1\).

For a backward prefix of length \(s\le L_k^\star\), the exact
low rank is computable using \(O(k)\) big-integer arithmetic
operations. This provides random access on almost the entire
wide strip and does not alter its density theorem.
The fraction discarded at level \(k\) tends to zero.

## Complete reset of forcing pairs

Use the notation from the left-strip proof:
\(v=v_k,\ P=D_{k-1},\ E=v(P+1),\ A=(v-1)(P+1)\),
\(D_k=E+\epsilon\), \(\epsilon=[k\ \mathrm{odd}]\).
For any prefix with \(s\le L_k^\star\), the smallest needed
input index is \(E-s-1\ge A+2v+3\).
On these indices the tag \(h_i\) is the greedy tag on the
forcing bit at old argument \(\lfloor i/v\rfloor\), with two
zeros required before a new tag.

In the old backward word, every complete low run is a pair.
Indeed, two adjacent low output positions follow each tag,
and tags are separated by at least three positions. The new
backward word starts with a complete pair because \(D_k-1,D_k\)
are low and \(D_k+1\) is high. Only its far endpoint can clip
a low run. Thus every complete old low pair is expanded into a
forcing run of \(2v\) positions. Any such forcing run touching
the queried input starts at least at \(A+4\), and the preceding
two forcing positions are zero. Its tags therefore have the
fully determined phase \(100100\ldots\), starting with 1.
The first selected run can be a suffix, but its phase is known.

All old arguments used here, including the two neighboring
positions needed to recognize a run boundary, are in the
previously computable strip. For \(k=4\) the largest old
offset plus two is at most \(\lfloor76/16\rfloor+2=6<10\).
For \(k\ge5\), write \(w=v/2\) and \(W_j^-=D_{j-1}+1\).
Then \(W_k^-=wW_{k-1}^-+1+\epsilon'\) for a bit \(\epsilon'\),
so \(\lfloor L_k^\star/v\rfloor+3\le W_{k-1}^-/2+1\).
This is at most \(L_{k-1}^\star\), since \(W_{k-1}^-\ge4w+10\):
at \(k=5\) use \(112\ge74\), and thereafter
\(W_{k-1}^-\ge(w/2)\cdot112\).
These bounds also keep the full old forcing pair and its reset
in the previously justified domain.

## Explicit recursion

Let \(G_k(s)\) be the backward low rank on the safely trimmed
prefix. At integral \(s>0\), write \(s=vq+r,\ 0\le r<v\);
let
\[
 c=G_{k-1}(q),\qquad
 b=\begin{cases}0&r=0,\\G_{k-1}(q+1)-c&r>0,\end{cases}
 \qquad u=v(c\bmod2)+rb .
\]
The number \(B(s)\) of tags in \([E-s,E-1]\) is
\[
 B(s)=
 \Big\lfloor\frac c2\Big\rfloor\Big\lceil\frac{2v}3\Big\rceil
       +\Big\lceil\frac{2v}3\Big\rceil
       -\Big\lceil\frac{2v-u}3\Big\rceil.
 \tag{*}
\]
The first term counts complete forcing pairs. The last two
terms count the suffix of length \(u\) of the remaining forcing
run, by subtracting the tags in its omitted prefix.

For a tag at distance \(t\ge0\) backwards from \(E-1\), let
\(q_0=\lfloor t/v\rfloor,\ r_0=t\bmod v,\ c_0=G_{k-1}(q_0)\).
It is zero if \(G_{k-1}(q_0+1)=c_0\), i.e. that old position is
high. Otherwise the within-run forward phase is
\(2v-1-r_0\) for even \(c_0\) (the later old block of the pair),
and \(v-1-r_0\) for odd \(c_0\) (the earlier block).
The tag is 1 exactly when that phase is 0 modulo 3.

Finally the shift of the two predecessor ranges gives **exactly**
\[
 G_k(s)=
 \begin{cases}
     2B(s)+h_{E-s-1}&k\text{ even},\\
     2B(s)-h_{E-s}&k\text{ odd}.
 \end{cases}
 \tag{**}
\]
For even \(k\) the right endpoint is \(D_k=E\) and \(h_{E-1}=0\);
for odd \(k\) it is \(D_k=E+1\) and \(h_E=0\).
This is the one-tag correction that the earlier asymptotic proof
only bounded in absolute value.

Each query asks for old arguments at a quotient and its nearest
neighbors. A query set of diameter \(d\) at one level calls old
arguments of diameter at most \(\lceil d/v\rceil+2\).
Starting from one argument, memoization therefore requires at most
four distinct queries per level. Each argument has \(O(k^2)\)
bits; the \(O(k)\) statement is an arithmetic-operation count,
not a constant-cost bit-model bound.

## Independent checks

`rank_wide_left.js` verifies every one of 59,061 backward prefix
ranks against a direct original-sequence evaluation on levels
\(3,\ldots,6\). `replay_left_segments.py` independently reconstructs
the forward tag stream and checks (*)–(**) on less densely sampled
intervals; its direct prefix tables agree.
The JavaScript code gives exact compressed examples through level
550, **not** a full enumeration at that index.

Related Lean result: `DyadicWord.lean` now independently checks
the abstract all-order four-position collar shape, `word_shape`,
in 2.348s (Lean 4.33.1; standard three axioms). This is stronger
than the earlier tag-only identities, but does not constitute a
Lean formalization of the complete sequence theorem, or a
stock-checker result.
