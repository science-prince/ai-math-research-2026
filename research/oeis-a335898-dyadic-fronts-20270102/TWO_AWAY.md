# All values two away from a dyadic power occur in A335898

Let \(a_n\) be the Booker–Alkan sequence
[OEIS A335898](https://oeis.org/A335898). Using the dyadic fronts,
the binary strips, and their exact rank recursions verified in this
folder, we prove:

> For every integer \(k\ge2\), both \(2^k-2\) and \(2^k+2\) occur.
> For \(k\ge3\) the first occurrence of \(2^k+2\), with
> \(v=2^k\) and \(W^+=R_{k-1}+1\), lies strictly after
> \((v+1)W^+\) and at or before \((v+2)W^+-2\).
> At least one occurrence of \(2^k-2\), with \(W^-=D_{k-1}+1\),
> lies in \([(v-2)W^-,(v-1)W^-]\).

Here \(R_k\) is the official last index before the first value above
\(2^k\); \(D_k\) is the exact last index below \(2^k\) proved in
[DYADIC_FRONTS.md](DYADIC_FRONTS.md). The official dyadic-band proof
is credited for \(R_k\), the initial powers, and occurrences of
\(2^k+1\); our front proof supplies \(2^k-1\).
The new result is the unconditional two additional infinite families.
It does not settle all-value surjectivity or claim a full Lean proof.

## 1. Two gates: two old exceptional values force the new one

Put \(v=2^k,w=v/2\). On the right let \(Q=R_{k-1}\), \(W=Q+1\),
\(U=(v+1)W\). The right wide strip up to \(U\) contains only \(v\)
and \(v+1\) after \(R_k\). For an input index \(i=U+t\), the
two possible denominators \(v\) and \(v+1\) query old right-strip
offsets
\[
 1+\Big\lfloor\frac{W+t}{v}\Big\rfloor,\qquad
 1+\Big\lfloor\frac{t}{v+1}\Big\rfloor .
 \tag{R}
\]
If \(0\le t<W-2\), both offsets are in the previous wide strip:
its length is \(W_{k-1}^+=R_{k-2}+1=2Q/v\) and
\(i\le v(Q+W_{k-1}^++1)-1=U+W-3\).
The preceding input \(U-1\), if needed, also has its child
in \(\{w,w+1\}\): under denominator \(v+1\) its quotient is
\(Q\), and otherwise the quotient is within the old strip.
Consequently the first value above \(v+1\) in this output region
must be \(v+2\). If at consecutive \(t,t+1\) both offsets in (R)
are old high bits, and no such output has already occurred, the
two children both equal \(w+1\) independently of the denominators.
The resulting output is \(v+2\) at \(U+t+2\le(v+2)W-2\).

For the left side put \(P=D_{k-1}\), \(W=P+1\),
\(A=(v-1)W\), and read input indices backwards as \(i=A-1-t\).
For denominators \(v\) and \(v-1\) the old backward offsets are
\[
 1+\Big\lfloor\frac{W+t}{v}\Big\rfloor,\qquad
 1+\Big\lfloor\frac{t}{v-1}\Big\rfloor .
 \tag{L}
\]
Use the previous safely trimmed left-strip length \(\Lambda\)
from [EXACT_LEFT_RANK.md](EXACT_LEFT_RANK.md), and allow
\(0\le t<v\Lambda-W-3\). This leaves space for two further past
input indices when using two consecutive witnesses.
All the relevant input indices are bigger than \(P\), and are
at most \(A-1<R_k\), so \(w\le a_i\le v\).
For any denominator in that range, its quotient is at least
the first index of the old safe left strip by the lower bound
on the quotient with denominator \(v\). It is at most
\(2P+2\le R_{k-1}\) by the lower bound \(w\) on denominators.
Thus every such child belongs to \(\{w-1,w\}\), since the old
safe strip and exact principal plateau join there.
In particular the denominators at the two consecutive inputs
are themselves at least \(v-2\), from their preceding inputs
in the just-described range. If either denominator equals \(v-2\)
we are done; otherwise only \(v,v-1\) occur. If all four bits
in (L) are old low bits, the next output is \(2(w-1)=v-2\).
For \(k\ge7\) the raw gate has length less than \(W-3\), as follows
from \(W=wW_{k-1}^-+1+\epsilon'\) and
\(\Lambda=W_{k-1}^--2w-4\), with \(\epsilon'\in\{0,1\}\).
So in either case the resulting occurrence is in \([A-W,A]\).

It remains to make the two same-side offsets exceptional at two
consecutive input points. The next section does this for all \(k\ge10\).

## 2. Periodic overlap on nearby integer grids

First note an elementary continuous lemma, applied below to
half-open intervals with integer endpoints.

**Grid lemma.** Suppose two grids have cell lengths \(B,C\) with
\(1\le C/B\le1+\eta\) and \(0\le\eta\le1/64\).
On a common interval of length at least \(4B\), suppose each
grid's cells have one bad residue modulo three (the phases may
differ). Then there is an interval of length at least \(2B/5\)
contained in one good cell of each grid.

Indeed, choose three successive full \(B\)-cells inside the
interval. The next \(C\)-boundary after the first \(B\)-start
is at displacement \(\delta\in[0,C)\). The displacements of
the matched \(C\)-boundaries for the three cells are
\(\delta+j(C-B)\), \(j=0,1,2\).
If \(\delta\le B/2\), match each \(B\)-cell with the \(C\)-cell
starting at that boundary; otherwise match with the \(C\)-cell
ending there. In either case the corresponding overlap has
length at least \(B/2-2\eta B\ge2B/5\).
The three candidates use three consecutive cells on each grid.
At most one is bad in each, so one matches good with good.

## 3. Coarsen and refine the two offset queries

Write \(W=W^+\) or \(W^-\), and use \(v'=v+1\) on the right,
\(v'=v-1\) on the left. At level \(j=k-1\) the two queries
have cell lengths \(v,v'\) and origins \(-W,0\) in the
raw variable \(t\). At an older level \(j\), multiply both cell
lengths by \(\prod_{\ell=j+1}^{k-1}v_\ell\), \(v_\ell=2^\ell\).
Their queries then are exactly
\[
 b_j(t)=1+\left\lfloor\frac{t+W}{B_j}\right\rfloor,\qquad
 c_j(t)=1+\left\lfloor\frac{t}{C_j}\right\rfloor,\qquad
 B_j=T_k/T_j,\quad C_j=(v'/v)B_j .
 \tag{N}
\]
This is the nested division identity: passing down one level
replaces a positive offset \(u\) by \(\lceil u/v_\ell\rceil\).
It applies to both strip constructions. Endpoints inside one
forcing block are addressed below, so no assumptions about tags
at a block boundary enter the proof. Given a raw offset in the
gate, all coarsened offsets lie in their allowed strips by the
domain inequalities in the respective rank proofs.

Let \(e\) be the smallest \(j\in[2,k-1]\) with \(W/B_j\ge10\)
(\([3,k-1]\) on the left), and put \(\gamma=W/B_e\), \(z=v_e\).
For \(k\ge10\), \(e\ge5\), \(10\le\gamma<10z\). Indeed, \(W\)
exceeds \(10v\), and \(W/T_{k-1}<4\) on the right or \(<2\)
on the left, so \(W/B_4<4\cdot 2^{10-k}<10\).
Minimality of \(e\) gives \(\gamma<10z\).

The raw interval \(0\le t\le(98/100)W\) is inside the right
gate. It is also inside the left gate for \(k\ge10\):
\(W=wW_{k-1}^-+1+\epsilon'\), \(W_{k-1}^-\ge5000w\)
because \(D_{k-3}+1\ge10000\) and
\(W_{k-1}^-\ge(w/2)(D_{k-3}+1)\).
Thus
\[
 v\Lambda-W-3 =
 W-(4w^2+8w+2\epsilon'+5) >(98/100)W+3 .
\]
All offset margin requirements of the gates hold on this raw interval.

### Bottom level

At level \(e-1\), the initial right or terminal backward
collar gives the exceptional bits \(110110\ldots\) for at
least the first 14 positions. Expanding these bits to
forcing blocks of width \(z\) shows that at level \(e\), on
each coordinate interval
\[
 [3h z+1,(3h+2)z-1),\qquad h=0,1,2,3,4,
 \tag{4}
\]
the exceptional bit of offset \(1+\lfloor u\rfloor\) is a
period-three word with two ones. The trimming excludes boundary
outputs where the predecessor tags could come from different
forcing runs. These intervals all lie within the allowed level
\(e\) strips (the shorter left one is already long enough at
\(e=5\) and grows faster than \(14v_e\) thereafter).

In units \(x=t/B_e\), the first query's continuous coordinate is
\(x+\gamma\), the second is \(x/(v'/v)\). Start by restricting
\(0\le x\le\min(2z,0.98\gamma)\) and momentarily omit the one-cell
margins in (4) and the ratio \(v'/v\). There is an interval
of length at least \(9.8\) in this range on which the first
coordinate lies in one of the untrimmed active bands
\([3hz,(3h+2)z]\):
* If \(10\le\gamma\le z\), the whole interval of length
  \(0.98\gamma\) lies in the first band.
* If \(z<\gamma<2z\), use whichever is larger of the first
  band's remainder and the second band's initial part.
  The possible lengths are \(2z-\gamma\) and
  \(\max(0,1.98\gamma-3z)\), whose maximum is at least
  \(0.96z/2.98>9.8\) since \(z\ge32\).
* If \(2z\le\gamma<10z\), any interval of length \(2z\) in this
  range meets one active band on an interval of length at least
  \(z/2\): there is either an entire \(z\)-segment of a band,
  or two end pieces totaling \(z\). Replacing \(2z\) by
  \(\min(2z,0.98\gamma)\) costs at most \(0.04z\).

Restoring the first coordinate's margins costs at most two units.
Restoring the second coordinate condition
\(x/(v'/v)\in[1,2z-1)\) costs at most \(1+1/v\) at the left
and \(1+(2z-1)/v<2\) at the right, since \(z\le v/2\).
More than four full units remain. Applying the grid lemma at level
\(e\) supplies an overlap in two exceptional cells, of length at
least \(2\min(B_e,C_e)/5\).

### Refine each level

A cell at level \(j-1\) splits into \(v_j\) equal cells at
level \(j\), since (N) keeps the same origins.
If the coarse cell is exceptional, its finer forcing block is
all ones. In the right word the tag pattern on that block is
periodic \(100\); in the backward left word it is still
period-three when read backwards. In either word the finer
exceptional output flags have exactly two ones per three
after excluding the first and last finer output cells of the
coarse cell. This follows from the two consecutive predecessor
tags: both then lie inside the one forcing block.
On the left, the two predecessor backward coordinates differ
only by one and by the fixed endpoint bit \(\epsilon\),
so excluding both boundary cells suffices regardless of \(\epsilon\).

Trim the current common interval by \(\max(B_j,C_j)\) at each end.
It remains inside the two complete forcing blocks, away from those
boundary cells. Its length in units of \(\min(B_j,C_j)\) is at
least \((2/5)v_j-2(1+\eta)>4\), since \(j>e\ge5\).
Apply the grid lemma again, choosing two finer exceptional cells
overlapping on at least \(2\min(B_j,C_j)/5\).
After the last refinement this length exceeds 2 in the actual
input coordinate. Thus it contains two consecutive integral
\(t,t+1\) and both raw queries are exceptional at each of them.
The respective gate argument proves the desired occurrence.

## Finite bases and independently checked evidence

For \(k=2,\ldots,6\), an independent direct integer recurrence
through index 8,000,000 checks both values. The remaining finite
cases are seven right gates \(k=3,\ldots,9\) (which also check
the right occurrence window at small levels) and three left
gates \(k=7,8,9\). The ten explicit offsets and their four
previous-strip bits are in `finite_gates.json`: each follows
by a finite exact rank calculation from the base words already
archived. Both `node witness_near_power.js finite_gates.json`
and `python3 verify_finite_gates.py` verify them. On the
left for \(k=3,\ldots,6\) the direct recurrence also checks
the stated interval, not merely occurrence.
The JavaScript verifier separately checks the constructive
nested-grid proof's steps from \(k=10\) through \(85\) on
both sides (152 controls), without attempting direct
enumeration of enormous prefixes. The all-order argument
above, not this finite range, establishes the infinite families.
