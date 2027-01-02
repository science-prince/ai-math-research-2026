# Sum the echo-walk holes at every weight scale

This sharper corollary uses the interior-hole lemma in [PROOF.md](PROOF.md).
It improves its earlier coefficient \(5/(4\sqrt7)\) without strengthening
the lemma, by charging the missing interior pairs at **all** scales.
The baseline \(\sqrt2/3\) is Paul Agyemang's result as linked by
[OEIS A399492](https://oeis.org/A399492).

## Sharper uniform block theorem

For every \(r\ge1,\ N\ge792\), the A399492 sequence satisfies
\[
 \boxed{\quad a_{r+N}-a_{r-1}\ \ge\
       \frac{10\sqrt{22}}{99}\,N^{3/2}-\frac{23}{132}N .\quad}
\]
Thus the liminf leading coefficient is at least
\(10\sqrt{22}/99\approx0.473779\), about 0.504% above the posted
\(\sqrt2/3\). This is still a lower bound, not the open upper bound.

## Integrated charge

Use the set \(E\) of \(N\) directed gap-walk edges from the block and
let \(M(K)\) be the number of missing pairs of positive integers
with weight \(x+y\le K\). Applying the interior-hole lemma with
\(t=\lceil3K/2\rceil\) gives, for \(K\ge40\),
\[
 M(K)\ \ge\
   \frac{(\lfloor K/10\rfloor-2)(\lfloor K/10\rfloor-3)}2
 \ \ge\ \frac{K^2}{200}-\frac{7K}{20}+6.
 \tag{1}
\]
Here \(\lfloor2t/3\rfloor=K\), \(\lfloor t/15\rfloor=\lfloor K/10\rfloor\),
and the final product comparison uses \(K\ge40\).
Equivalently the binomial lower bound
\(M(K)\ge\binom{(\lfloor K/10\rfloor-2)_+}{2}\) is valid
for all \(K\ge0\) (it is zero below 40).

Each missing pair of weight \(u\le t\) contributes \(t+1-u\)
to the replacement charge, exactly once for each \(K=u,\ldots,t\).
Hence, rather than using only one interior cutoff, the exact
replacement argument gives
\[
 \sum_{(x,y)\in E}(x+y)\ge
 N(t+1)-\frac{t^3-t}{6}+\sum_{K=1}^{t}M(K).
 \tag{2}
\]
If desired, the discrete binomial lower envelope in (1) sums to
\(10\binom{(h-2)_+}{3}+(b+1)\binom{(h-2)_+}{2}\) at \(t=10h+b\),
\(0\le b<10\).

For a convenient polynomial form, the terms of the polynomial
in (1) at \(1\le K<40\) each exceed the zero bound by at most 6,
so their summed deficit is at most 234. Summing the polynomial
and substituting in (2) yields
\[
 \sum_{(x,y)\in E}(x+y)
 \ge Nt-\frac{33}{200}t^3 + N-\frac{69}{400}t^2
                 +\frac{2397}{400}t-234 .
 \tag{3}
\]
Let \(t_*=\sqrt{200N/99}\), \(t=\lfloor t_*\rfloor\).
For \(N\ge792\) we have \(t\ge40\), so the final two terms
in (3) together are nonnegative. On \(u\in[t,t_*]\), the
function \(Nu-(33/200)u^3\) increases with derivative at most
\(N\), hence using \(t\) instead of \(t_*\) costs at most \(N\),
canceling the separate \(+N\) in (3).
At \(t_*\) this function equals \((2/3)Nt_*\).
Since \(t^2\le t_*^2\), we obtain
\[
 \sum_{(x,y)\in E}(x+y)
     \ge \frac23 Nt_*-\frac{69}{400}t_*^2 .
\]
Finally the block sum \(a_{r+N}-a_{r-1}\) is at least half this
weighted edge sum. The coefficient is
\(\sqrt{200/99}/3=10\sqrt{22}/99\), with error
\((69/800)(200/99)N=(23/132)N\).

## Exact replay

`python3 audit_multiscale.py` checks the discrete binomial and
polynomial bounds, exact charging identity and optimized inequality.
`node check_multiscale.js` independently recomputes the sequence
using a set of earlier positions and uses exact integer square checks.
Two replays agree on the 4,800-gap prefix digest. The finite checks are
independent verification controls, not part of the proof of (1)–(3).
