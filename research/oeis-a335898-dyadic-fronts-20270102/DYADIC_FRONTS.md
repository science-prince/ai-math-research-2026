# Exact dyadic fronts in the Booker–Alkan recursion (A335898)

Let \(a_1=a_2=1\), and for \(n\ge3\) put
\[
 a_n=a_{\lfloor(n-1)/a_{n-1}\rfloor}+a_{\lfloor(n-2)/a_{n-2}\rfloor}.
\]
Write \(T_k=2^{k(k+1)/2}\), \(v_k=2^k\).

## Dependencies and scope

This is an advance on, not a replacement for, the official
[dyadic-band reduction](https://github.com/lefttosolve2/open-math-agents/blob/7ad41a7b0628e037b88bd48e4ae76240ce1b99a2/reductions/oeis-a335898.R1.H1.R1.lean)
(blob `a9fd9ac569d7beabe5bea23d3652410a1e07bf74`). Its constructive
`bands` induction, starting at \(R_2=28\), uses
\(R_{k+1}=2^{k+1}(R_k+1)\). Its upper bound and witness at \(R_k+1\) give
\[
 R_k\ge3T_k,\qquad a_n\le v_k\ (1\le n\le R_k),
 \qquad a_{R_k+1}=v_k+1.
 \tag{P}
\]
Its `envelope` gives \(a_n\ge v_k\) for every \(n\ge2T_k\).
In particular, \(R_k+1\) as the first index above \(v_k\), the existence
of long flat bands, and the leading \(\ln a_n\sim\sqrt{2\ln2\,\ln n}\)
are already consequences of the official result. They are **not** new claims
here. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/7ad41a7b0628e037b88bd48e4ae76240ce1b99a2/reductions/oeis-a335898.R1.lean)
formalizes basic well-definedness and the surjectivity question.
The recurrence is [OEIS A335898](https://oeis.org/A335898), contributed
by Altug Alkan following an Andrew R. Booker suggestion; the official
statement credits @eltociear and the band file credits @jh005479-sudo
for the underlying recurrence lemma. The band file is fully credited for (P).

Our new objects are an exact **last** index strictly below each dyadic
threshold, a right-hand periodic collar, and the resulting bounded
occurrence windows. No surjectivity, new official Lean proof, or priority
claim is made.

## Theorem 1 (exact left front)

Let \(D_k=\max\{n\ge1:a_n<2^k\}\), which exists by the official envelope.
Then
\[
 D_2=13,\qquad D_3=111,\qquad
 D_{k+1}=2^{k+1}(D_k+1)+[k\text{ even}]\quad(k\ge3).
 \tag{1}
\]
For \(k\ge3\), the four entries at \(D_k-2,D_k-1,D_k,D_k+1\) are
\(v_k,v_k-1,v_k-1,v_k\), respectively.

The finite seeds in `seed_dyadic.py` check \(n<2T_2\) and
\(n<2T_3\); (P) and the lower half of the official envelope discharge the
infinite portions. At \(k=3\), \(R_3=232\), and the useful induction
invariants \(D_k\ge4v_k+1\), \(R_k\ge2D_k+3\) hold.

Fix \(k\ge3\). Use \(v=v_k\), \(m=2v\), \(D=D_k\), \(R=R_k\);
put \(B=m(D-1)\), \(E=m(D+1)\), and \(R'=m(R+1)\).
For each index \(i\) in \([B-2,E+1]\), the preceding dyadic results
imply \(v\le a_i\le m\): here \(i>D\) and \(i\le R'\).
If \(a_i<m\), then
\[
 i\ \ge\ m(D-1)-2\ \ge\ (m-1)(D+1),
 \qquad
 \lfloor i/a_i\rfloor\le2D+2\le R.
\]
The first comparison uses \(D\ge2m+1\), and the second uses
\(i\le m(D+1)+1\). Thus this quotient lies in the existing exact
plateau \([D+1,R]\), where \(a=v\).

If \(a_i=m\), the quotient \(\lfloor i/m\rfloor\) is one of
\(D-2,D-1,D,D+1\). By the left-front invariant its value is \(v-1\)
precisely when \(B\le i<E\), and \(v\) otherwise. Therefore let
\[
 h_i=[B\le i<E\ \text{and}\ a_i=m].
\]
The child term at \(i\) equals \(v-h_i\), and
\(a_n=m-h_{n-1}-h_{n-2}\) for \(B\le n\le E+2\).
Since \(h_{B-2}=h_{B-1}=0\), throughout \([B,E-1]\) the state
\(h_i\) is exactly the repeating word \(1,0,0\), starting with \(1\)
at \(B\). This proves the longer collar identity
\[
 a_{B+j}=m-[j\not\equiv0\bmod 3]\qquad(0\le j<4v).
 \tag{2}
\]

At \(E,E+1\) the tags are zero by definition. The last nonzero tag
before \(E\) is at \(E-1\) if \(4v\equiv1\pmod3\) (\(k\) even)
and at \(E-2\) if \(4v\equiv2\pmod3\) (\(k\) odd).
Hence the last low value in the collar is at \(E+1\) in the first
case and at \(E\) in the second case. It equals \(m-1\);
the new four-position left invariant follows from the same
\(1,0,0\) word and the two zero tags at the end.

This is the last low value globally. For \(E+2\le n\le R'\),
both predecessor indices \(i\ge E\) have \(a_i\le m\) by (P), so
their quotient indices are at least \(\lfloor E/m\rfloor=D+1\)
and each child is at least \(v\). For \(n>R'\), the official envelope
directly gives \(a_n\ge m\), as \(R'\ge3T_{k+1}\).
Finally the new invariants follow from \(D'\ge m(D+1)\) and
\[
 R'-2D'\ge m(R+1)-2m(D+1)-2\ge2m-2>3.
\]
This completes the induction.

## Theorem 2 (exact right collar)

For every \(k\ge3\),
\[
 a_{R_k+j}=v_k+[j\not\equiv0\bmod3]\qquad(0\le j\le2v_k).
 \tag{3}
\]
At \(k=2\) the three seed values \(a_{R_2+1},a_{R_2+2},a_{R_2+3}\)
are \(5,5,4\).

For the induction write \(v=v_k\), \(Q=R_{k-1}\), \(d=D_{k-1}\)
and \(R=R_k=v(Q+1)\). We have \(Q\ge2d+2\) and \(Q+1\ge2v\):
for \(k=3\) these are \(28\ge28\) and \(29\ge16\); subsequently
the first follows from Theorem 1's invariant, and the second from
\(R_k=v(Q+1)\ge2v^2\ge4v\). The exact plateau at the previous
threshold is \([d+1,Q]\); the first two indices after it have
value \(v/2+1\) by induction.

At \(i=R-1\) the denominator is \(v\) and the quotient is \(Q\);
at \(i=R\) it is \(v\) and the quotient is \(Q+1\). For an
\(i\in[R,R+2v-1]\) whose denominator is \(v\), the quotient is
\(Q+1\) or \(Q+2\), so its child term is \(v/2+1\).
If its denominator is \(v+1\), instead, the quotient lies in
\([d+1,Q]\): the lower inequality follows from
\(R=v(Q+1)\ge(v+1)(d+1)\), and the upper from
\(R+2v-1<(v+1)(Q+1)\). Its child term is \(v/2\).
If \(h_i\) denotes the excess of the child over \(v/2\), then
\(h_{R-1}=0,h_R=1\), and from then on the recurrence is
\(a_n=v+h_{n-1}+h_{n-2}\). Its tags are \(1,0,0\) periodically
on \([R,R+2v-1]\): adjacent tags never both equal 1, and the tag
is 1 exactly when the preceding two are 0. This simultaneously
justifies that no other denominator is entered during this interval.
Evaluating the last pair at \(R+2v\) proves (3), including its endpoint.

## Consequences

* The maximal contiguous dyadic plateau **containing the old
  guaranteed band** \([2T_k,3T_k]\) is exactly
  \([D_k+1,R_k]\). The immediately adjacent values lie strictly
  below and strictly above \(2^k\), respectively. This assertion does
  not rule out other disjoint plateaux of the same value.
* If \(2^k<w<2^{k+1}\), every occurrence of \(w\) lies in
  \([R_k+1,D_{k+1}]\). Both ends are sharp for the whole block of
  intermediate values: at the first end the value is \(2^k+1\), and
  at the last it is \(2^{k+1}-1\). On this window,
  \(\max a_n\le 2^{k+1}\), so testing the nonzero residue
  \(w\bmod 2^{k+1}\) there is equivalent to testing exact occurrence.
  This does not show that all such residues are present.
* Since \(T_{j+1}=2^{j+1}T_j\), the normalized left front converges to
  \[
  \rho_-=\frac{111}{64}
     +\sum_{j\ge3}\Big(\frac1{T_j}+
                 \frac{[j\text{ even}]}{T_{j+1}}\Big)
      \approx1.75103808195860.
  \]
  The official right-front formula likewise gives
  \(\rho_+=R_2/T_2+\sum_{j\ge2}1/T_j\approx3.64163256065515\).
  The exact principal plateau has asymptotic length
  \((\rho_+-\rho_-)T_k\approx1.89059447869656\,T_k\).
  Replacing the old \(2T_k\) cutoff on where a value strictly below
  \(2^k\) can occur saves asymptotically
  \(1-\rho_-/2\approx12.4481\%\) of that index horizon.

## Replay

`python3 seed_dyadic.py` checks the small seeds.
`python3 audit_dyadic.py` evaluates predecessor denominators directly;
`node replay_dyadic.js` instead stores the preceding child values.
Both calculate the same exact 32,000,000-term byte stream and every
displayed endpoint for \(k=2,\ldots,6\), and check both collars within
that range. The \(k=7\) number is an all-order theorem output plus a
separate local collar check using verified old child values: a full
large-index sequence scan through it was **not** performed.
The finite audits are checks of the paper argument, not its all-order
justification. None of these claims settles OEIS surjectivity.
