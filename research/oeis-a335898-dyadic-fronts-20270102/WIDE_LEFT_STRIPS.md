# Wide strips just before the dyadic left fronts

This is a mirror distribution theorem to [WIDE_RIGHT_STRIPS.md](WIDE_RIGHT_STRIPS.md).
Use the exact last-below fronts \(D_k\) proved in
[DYADIC_FRONTS.md](DYADIC_FRONTS.md), \(v_k=2^k\),
and \(T_k=2^{k(k+1)/2}\).
For \(k\ge3\) write
\[
 W_k^-=D_{k-1}+1,\qquad S_k^-=W_k^--4.
\]
The strip is the \(S_k^-\) positions ending at \(D_k\), now read
**backwards**. Only \(v_k,v_k-1\) occur throughout it. Define
\[
 G_k(s)=\#\{0\le i<s:a_{D_k-i}=v_k-1\}
 \qquad(0\le s\le S_k^-,\ s\ \mathrm{integral}),
\]
extended by linear interpolation. We prove the same sharp density
scale as at the right fronts, with the left-front scale constant and
its own normalization. This file proves density, not exact rank. The [follow-up note](EXACT_LEFT_RANK.md)
gives exact rank on a safely trimmed suffix. No global value density or
surjectivity is claimed.

## Binary backward strip

At \(k=3\) check the 10 positions ending at \(D_3=111\) directly.
For \(k\ge4\), put \(v=v_k,w=v/2,D=D_{k-1},R=R_{k-1}\),
\(E=v(D+1)\), \(A=(v-1)(D+1)\). The front theorem says
\[
 D_k=E+\epsilon,\quad \epsilon\in\{0,1\},\qquad a_{D_k}=v-1.
\]
For every \(i\in[A,E+1]\), \(w\le a_i\le v\) by the two endpoint
bounds. When \(a_i<v\), its quotient lies in \([D+1,R]\):
\(i\ge A=(v-1)(D+1)\), and \(i\le v(D+1)+1\) implies
\(\lfloor i/a_i\rfloor\le2D+2\le R\). Thus its child equals \(w\).

When \(a_i=v\), its quotient lies in
\([D+1-\lceil(D+1)/v\rceil,D+1]\), hence in the old backward
strip or at \(D+1\) itself. For this use
\(\lceil W_k^-/v\rceil\le S_{k-1}^-\).
At \(k=4\) this reads \(7\le10\).
For \(k\ge5\), the front identity gives
\(W_k^-=w W_{k-1}^-+1+\epsilon'\) with \(\epsilon'\in\{0,1\}\);
since \(W_{k-1}^-\ge112\), the quotient by \(2w\) is at most
\(W_{k-1}^-/2+1/w\le W_{k-1}^--4\), giving the result.
The old child is therefore \(w\) or \(w-1\).

Let \(g_i\) be 1 if the child under denominator \(v\)
equals \(w-1\), and \(h_i\) be 1 if the actual child equals \(w-1\).
Thus \(h_i\) is 1 iff \(g_i=1\) and \(a_i=v\). For \(i\ge A+2\)
in the interval the recurrence gives
\(a_i=v-h_{i-1}-h_{i-2}\). Therefore the tags follow the
same rule as on the right: choose a tag on a forcing position only
when the two preceding tags are zero. Starting at \(n=A+3\),
the preceding two tags cannot both be 1, so \(a_n\in\{v,v-1\}\).
All asserted strip positions are after \(A+3\) because
\(D_k-S_k^-+1=A+\epsilon+5\).

## Transfer count and asymptotic form

For integral \(1\le s\le S_k^-\), evaluate the forcing and tag counts
on input indices \([E-s,E-1]\). On reversing these indices, each
old position beginning at \(D\) is repeated \(v\) times. Hence the
forcing count is exactly \(F=vG_{k-1}(s/v)\).
The true count \(G_k(s)\) is the sum of the two predecessor-tag
counts for the \(s\) consecutive output positions ending at \(D_k\).
Relative to two copies of \([E-s,E-1]\) these predecessor ranges
are shifted by \(\epsilon\) and \(\epsilon-1\), respectively.
Only one is shifted, by one, so the difference from twice the
tag count on that input interval has absolute value at most 1.

Among the forcing runs inside the interval, each except possibly
the first (clipped by the left endpoint) has length at least \(v\).
Thus there are at most \(F/v+1\) of them. A run of length \(r\)
has \(r/3+O(1)\) tags with a discrepancy at most 1: the rule
on an all-one run is \(1,0,0\) repeated up to the phase at entry.
This proves the same transfer bound as on the right,
\[
 \left|G_k(s)-\frac23 v_kG_{k-1}(s/v_k)\right|
      \le 2G_{k-1}(s/v_k)+3 .
 \tag{1}
\]
It also extends to real \(s\) by interpolation.

For \(k\ge4\), reversing the terminal short collar from \(D_k\)
gives the low bits \(1,1,0\) periodically for the first at least
\(v_k\) positions. This follows from the period-three left collar,
including its two final output positions:
if \(\epsilon=1\) then its length \(2v_k\equiv1\bmod3\);
if \(\epsilon=0\) then \(2v_k\equiv2\bmod3\).
In both cases the offset backwards from \(D_k\)
is low exactly when it is not 2 modulo 3.
Thus the interpolated terminal rank for \(1\le s<v_k\)
is exactly the same \(\Phi(s)\) as on the right.

Let \(j=j_-(k)\) be the smallest \(j\in[3,k]\) with
\(L=T_k/T_j\le S_k^-\), set \(x=S_k^-/L\).
Then \(1\le x<v_j\) for all sufficiently large \(k\).
The inequality \(S_\ell^-/v_\ell\le S_{\ell-1}^-\) was checked
above; thus every recursive application of (1) has a valid argument.
By \(G_\ell(x)\ge1\) for \(x\ge1\), the relative errors in
the transfer are at most \(15/(2v_\ell)\), just as for the
right-strip proof. Multiplication gives
\[
 \frac{G_k(S_k^-)}{S_k^-}
    =\left(\frac23\right)^{k-j_-(k)}
      \frac{\Phi(x)}{x}\bigl(1+O(2^{-j_-(k)})\bigr).
\]
Here \(S_k^-/T_{k-1}\longrightarrow\rho_-\in(1,2)\) by the
exact front theorem. Hence \(j_-(k)=\sqrt{2k}+O(1)\), giving
\(\Theta((2/3)^{k-\sqrt{2k}})\) for this low density.
After dividing out the precise factor \((2/3)^{k-j_-(k)}\),
the liminf is \(2/3\) and the limsup is 1:
take \(k=j(j+1)/2-\lfloor j/2\rfloor\) for the former, and
\(k=j(j+1)/2\) for the latter, when \(x\to\rho_-\in(1,2)\).
The limit calculation is one-sided and local to the stated strips.

## Replay

`python3 replay_left_word.py` directly computes the original sequence
through 3,672,195, and separately regenerates each tested tag word
from the previous finite binary strip. `node check_left_counts.js`
uses a child-cache recurrence and checks 59,281 backward prefixes,
including the shift bound and exact forcing counts at levels 4–6.
Both terminal tables and full-prefix byte digests agree.
Level 3 is a finite seed, not a level to which the new transfer has
been applied. A pilot that also applied the transfer at the exceptional seed
correctly failed; both published receipts use the proved domain.
