# Finite-pool obstruction strengthened by aligned prime-power gaps

**Conditional stage.** This strengthens the [three-front paper](PrimeFronts.md) under the assumption that all sufficiently late terms use primes from a single finite set \(P\). It proves subexponential growth and a mixed support \(\{2,q\}\) for at least one fixed odd prime \(q\), but does **not** prove that such a finite prime pool is impossible, determine \(q=3\), or prove surjectivity.

## 1. Main strengthening

Write \(M(N)=\max_{1\le j\le N}a_j\). Under the finite-tail-\(P\) assumption, define \(M_{\mathrm{mix}}(N)\) to be the maximum of the terms through \(N\) whose exact prime support contains at least two primes (use 1 if none). There are positive constants \(c_P,K_P\), allowed to depend also on the finite exceptional prefix, such that for every sufficiently large \(N\),
\[
M_{\mathrm{mix}}(N)\ge c_P M(N),\qquad
\log M(N)\le K_P\sqrt N .
\]
In particular for each \(p\in P\) there are at most \(O_P(\sqrt N)\) terms of exact singleton support \(\{p\}\) through \(N\). All singleton time frequencies are zero under the finite-pool assumption. This is stronger than the preceding necessary condition that positive maximal rate would require three simultaneous leader primes.

We use two already proved facts from [Sections 1 and 3 of the first paper](PrimeFronts.md).

1. Adjacent terms are coprime. Once the finite-tail assumption holds, the rational \(S\)-unit theorem excludes \(P\)-smooth sums at all sufficiently late updates. Adjacent normalized \(S\)-unit pairs have a unique integer scale by coprimality. A nonsmooth sum is eventually unused: tail values are \(P\)-smooth and the finitely many pre-tail values have a fixed maximum, below \(a_{n-2}+a_{n-1}\) eventually. Consequently
   \[
   a_n<a_{n-2}+a_{n-1}
   \]
   at every sufficiently late update, independently of which support is then selected.
2. For any exact support \(U\) within \(P\), its terms follow the increasing queue of exact-\(U\) positive integers. When \(|U|\ge2\), the \(N\)-th item of that queue has logarithm \(O_P(\sqrt N)\) uniformly over the finitely many \(U\): take exponents between 1 and \(\lceil N^{1/|U|}\rceil\). Hence \(\log M_{\rm mix}(N)=O_P(\sqrt N)\); enlarge the constant to cover early mixed terms outside \(P\). Also \(P\) contains 2 and 3, since all their powers occur.

### Multiplicative alignment with bounded gaps in base-two exponents

Set \(\rho=21/20\) and \(\eta=\log\rho/\max_{p\in P}\log p\). Consider the sequence of points
\[
v_k=\bigl(k\log 2/\log p\bmod 1\bigr)_{p\in P},\quad k=0,1,2,\ldots
\]
on the finite-dimensional torus, with the maximum of circular coordinate distances. By total boundedness, **finitely many points from this very sequence** form an \(\eta\)-net for it: cover the torus with sufficiently small boxes and choose one historical sample point from each box that the sequence visits. Let \(B\) bound the selected point indices. For any integer \(k\ge B\), choose one such index \(j\le B\) close to \(v_k\). Then \(k'=k-j\in[k-B,k]\) satisfies \(\|k'\log2/\log p\|_{\mathbb R/\mathbb Z}\le\eta\) for every \(p\in P\). No density or independence of the logarithms is assumed, and this argument provides a bounded **backward** gap (which is what the application requires).

Put \(X=2^{k'}\). For all sufficiently large \(k\), each \(p\in P\) therefore has a positive integer exponent \(e_p\) such that
\[
X/\rho\le p^{e_p}\le \rho X.
\]
Set \(Y=X/\rho\). Every pure power of \(p\) strictly below \(Y\) is at most \(p^{e_p-1}\le \rho X/p=\rho^2 Y/p\), including the case of equality \(p^{e_p}=Y\).

### A genuinely mixed term is required to cross a gap

Take the first index \(n\) with \(a_n\ge Y\). It exists because the terms are distinct positive integers. For all sufficiently large \(Y\), \(n\) is so late that both predecessors are in the \(P\)-tail and the strict no-overshoot inequality holds. This follows simply by taking \(Y\) above the maximum of the finitely many positions through the necessary cutoff (including two predecessor positions). Both predecessor terms are **strictly** smaller than \(Y\).

If the predecessors are pure powers, they have different prime bases by coprimality. Their sum is therefore at most
\[
\rho^2Y(1/2+1/3)=\frac{2205}{2400}Y<Y .
\]
If one is a pure power and the other has mixed support and value at most \(Y/4\), their sum is at most
\[
(\rho^2/2+1/4)Y=\frac{641}{800}Y<Y .
\]
If both are mixed and at most \(Y/4\), their sum is at most \(Y/2\). Late terms exceed 1, so those are all the cases except that **one mixed-support predecessor exceeds \(Y/4\)**. In every listed case the sum is below \(Y\), contradicting \(Y\le a_n<a_{n-2}+a_{n-1}\). Hence some mixed-support term through this first crossing is \(>Y/4\).

For an arbitrary sufficiently large history maximum \(M(N)\), take \(k=\lfloor \log_2 M(N)\rfloor\) and choose \(k'\in[k-B,k]\) as above. Then
\[
\frac{M(N)}{2^{B+1}\rho}<Y=\frac{2^{k'}}{\rho}\le M(N).
\]
The first crossing index is \(\le N\), so \(M_{\rm mix}(N)>Y/4>M(N)/(2^{B+3}\rho)\). Combining this with the mixed-queue bound proves both assertions. These comparisons use only the fixed pool \(P\), the finite initial cutoff, and a fixed finite net. No effective small bound on \(B\) is claimed.

As a consistency check on the scale, if \(d\) is the largest cardinality of an exact support occurring infinitely often under the finite-pool assumption, then \(\log M(N)\gg_P N^{1/d}\) as well: beyond finitely many exceptional choices, \(N\) distinct integers lie in finitely many support queues of size at most \(d\), each with at most \(O_P((1+\log M(N))^d)\) terms no greater than \(M(N)\). This does not contradict the upper bound when \(d\ge2\).

## 2. A mixed-support consequence of the conditional growth bound

For every \(N\), the number of even-sum updates \(n\in[3,N]\) is at least \(\lfloor (N-2)/3\rfloor\), by the three-update parity argument in the [first paper](PrimeFronts.md). Discard the fixed pre-tail prefix. In an even-sum update where the only prime of \(P\) dividing \(s_n\) is 2, the \(P\)-smooth selected output must be a pure 2-power: its support is contained in the support of \(s_n\), and value 1 has already been used. By the new growth bound there are only \(O_P(\sqrt N)\) such pure-2 selections through time \(N\), because the powers are distinct and at most \(M(N)\).

So the union over odd \(q\in P\) of update indices \(n\) with \(2q\mid s_n\) contains at least
\[
N/3-O_P(\sqrt N)
\]
updates by time \(N\). Since \(P\) is finite, **some single fixed odd prime \(q\in P\)** has
\[
\limsup_{N\to\infty}\frac{\#\{3\le n\le N:2q\mid s_n\}}{N}
\ \ge\ \frac{1}{3(|P|-1)}.
\]
For example choose a witnessing maximizing \(q\) at each cutoff and take an unbounded subsequence with the same \(q\); the number of members is finite. Equivalently use subadditivity of limsup for the finite union. This is an upper natural density for a fixed prime, not a lower density or a claim that the selected \(q\) is always the same maximizer at finite cutoffs. There are infinitely many such eligible sums, so every positive integer with support contained in \(\{2,q\}\) eventually appears by greediness. Neither \(q=3\) nor all possible finite supports follows.

The same counting argument is valid with any prime \(p\in P\) whose eligible update set is known to have positive upper natural density: after subtracting its \(O_P(\sqrt N)\) pure selections, some fixed \(q\ne p\) has positive upper natural density of joint \(pq\)-eligibility. This does not independently prove positive upper density for 3.

## 3. Exact arithmetic spot checks and remaining scope

[GapAudit.js](GapAudit.js) uses only integer inequalities for the interval \([20X/21,21X/20]\) and for the sums of the immediately preceding same-base powers. It searches the indicated finite exponents for four sample prime pools and checks, at every observed alignment, the exact forbidden-sum calculations. [GapAudit.log](GapAudit.log) records 726 alignments for \(\{2,3\}\), 42 for \(\{2,3,5\}\), and one at \(k=7462\) for \(\{2,3,7,11\}\) in the searched range. There are zero observations in that range for \(\{2,3,5,7\}\), which is not a contradiction to the existence of a pool-dependent bounded gap. These are spot checks of the threshold implementation, not premises of the bounded-gap argument and not a numerical test that the actual recurrence has finite prime support.

This strengthens one conditional branch but leaves both the finite-pool question and the official unrestricted surjectivity step open. It does not turn the local mod-6 countermodel in the first paper into an actual trajectory. No Lean, stock or official submission.
