# A365642: a five-term obstruction and synchronization of prime-power fronts

**Research stage; surjectivity not proved.** We prove unconditional local structure and the occurrence of every 2-power and 3-power; under a finite-tail prime set we derive a pointwise three-front constraint, and hence exclude an ultimately periodic exact-support word. This neither rules out a finite prime set nor proves that all 6-smooth numbers occur.

Let \(a_1=1,\ a_2=2\). For each **update index** \(n\ge3\), put \(s_n=a_{n-2}+a_{n-1}\); \(a_n\) is the least positive value not used previously with \(\operatorname{rad}(a_n)\mid s_n\). An update is \(d\)-eligible if \(d\mid s_n\). Term/occurrence positions and update indices use the same one-based numbering.

## 1. Coprimality and exact-support queues

The recurrence is well-defined since arbitrarily high powers of any prime dividing \(s_n>1\) are eligible. Distinctness follows from the selection rule. If the previous two terms are coprime, their sum is coprime to each of them. The support of the next term is contained in the support of that sum, hence the new term is coprime to both. Starting from 1 and 2, **any three successive terms are pairwise coprime**.

For a nonempty prime set \(U\), let \(b_{U,1}<b_{U,2}<\cdots\) enumerate the integers with exact prime support \(U\). The terms of the sequence having that support are an initial segment of this list, in its displayed order. At every greedy choice with support \(U\), all values of the same exact support were eligible for that update, so no smaller such value can still be unused. The only seeded value with nonempty support is 2, already first for \(U=\{2\}\). This queue observation is noted in [the OEIS entry](https://oeis.org/A365642) and not claimed as new. In particular the \(k\)-th occurrence with singleton support \(\{p\}\), if it exists, is exactly \(p^k\).

## 2. An unconditional local trichotomy

**Theorem.** For each \(n\ge5\) with \(a_n>4\), at least one of the following holds:

1. Some \(j\in\{n-2,n-1,n\}\) overshoots its defining sum, \(a_j>s_j\). In that case \(s_j\) had already occurred.
2. Among \(a_{n-4},\ldots,a_n\) a term with at least two distinct prime divisors has value at least \(a_n/4\).
3. Among those same five terms there are pure powers of **three distinct prime bases**, each with value at least \(a_n/4\).

**Proof.** A previously unused \(s_j\) is eligible at update \(j\), so an overshoot implies reuse. Suppose there is no overshoot or large mixed-support term, and write \(X=a_n\). Since all terms of value at least \(X/4>1\) in the window must then be pure prime powers, \(a_n\) has prime base \(p\). From \(a_n\le a_{n-1}+a_{n-2}\) choose a preceding index \(r_1\) with \(a_{r_1}\ge X/2\). As \(r_1\ge n-2\ge3\), this update also does not overshoot; choose its predecessor \(r_2\) within two positions with \(a_{r_2}\ge a_{r_1}/2\ge X/4\). The \(r_1\)-term has base \(q\ne p\) by three-term coprimality. If there are not three distinct bases above the threshold, the \(r_2\)-term must have base \(p\), since it is coprime to the \(r_1\)-term.

The unused other predecessor at update \(n\), and the unused other predecessor at update \(r_1\), each belongs to a consecutive triple already containing pure powers of \(p\) and \(q\). Neither can use either prime. Without a third large pure base or a large mixed-support term each is therefore **strictly** less than \(X/4\). It follows that \(a_n<a_{r_2}+X/2\). By the pure-power queue \(r_2<n\) implies \(a_{r_2}\le a_n/p\le X/2\), contradiction. ∎

This proof uses neither an asymptotic assumption nor computation. Both selected predecessors are within the specified five positions, and the two inequalities used are at update \(n\) and one of \(n-1,n-2\), never at an untested earlier update.

## 3. Finite-tail prime pool: a pointwise size bound

Call an integer \(P\)-smooth if all its prime divisors lie in a fixed finite prime set \(P\). Suppose **conditionally** that for sufficiently large \(n\), all \(a_n\) are \(P\)-smooth, with no assumption about their earlier prime factors. Let
\[
C_p(N)=\#\{j\le N:\operatorname{supp}(a_j)=\{p\}\},\qquad
F_p(N)=C_p(N)\log p,\qquad
M(N)=\max_{1\le j\le N}a_j .
\]
Let \(F_{(3)}(N)\) denote the third largest of the \(F_p(N)\) for \(p\in P\), padded by zero if needed. **There exists a constant \(K>0\) such that, for all \(N\ge1\),**
\[
\boxed{\log M(N)\le \log 4+\max\{K\sqrt N,\ F_{(3)}(N)\}.}
\]
Thus if the largest front exceeds the \(K\sqrt N\) scale, three different pure-power fronts must all be at least one quarter of the *historical maximum in actual value*. The fronts need not attain that scale at the same update.

**S-unit step.** The classical rational \(S\)-unit theorem (see [Evertse, Invent. Math. 75 (1984), 561–584](https://doi.org/10.1007/BF01388644)) gives finitely many rational \(P\)-unit solutions of \(X+Y=1\). Whenever \(a_{n-2},a_{n-1},s_n\) are \(P\)-smooth, taking \(X=a_{n-2}/s_n,\ Y=a_{n-1}/s_n\) gives such a solution. The input pair is coprime, so its reduced ratio determines the positive integer pair uniquely; there is no free common multiplier. There are consequently only finitely many such adjacent pairs, and each occurs at most once by distinctness. At every sufficiently late update the sum is not \(P\)-smooth. It is also not previously used: the tail consists of \(P\)-smooth terms, and the finitely many pre-tail exceptions have a fixed maximum, while \(s_n\to\infty\) by distinctness. Since the sum itself is then eligible, one gets the eventual **strict** bound \(a_n<s_n\).

**Mixed supports.** Let \(B=\max P\). For any \(U\subseteq P\) with \(|U|=r\ge2\), take \(L=\lceil N^{1/r}\rceil\). The \(L^r\ge N\) different numbers \(\prod_{p\in U}p^{e_p}\), \(1\le e_p\le L\), have exact support \(U\) and are at most \(B^{rL}\). Therefore any such sequence term appearing through time \(N\) has \(\log a_j=O_P(\sqrt N)\) by the queue rule. Choose \(K\) uniformly over all supports and large enough to absorb the finitely many early values and the finite overshoot prefix. No estimate on an \(S\)-unit threshold is asserted.

**Apply the window at the actual maximum.** Let \(i\le N\) be the first index with \(a_i=M(N)\). If it lies in the fixed prefix before all three relevant updates satisfy \(a_j<s_j\), its log is absorbed by \(K\sqrt N\). Otherwise apply Section 2 at \(i\). In case 2 it gives \(M(N)\le 4\exp(K\sqrt N)\). In case 3 the three witnessed pure powers lie at indices \(\le N\), and are each bounded by their own front \(\exp F_p(N)\) (choose the prefix also so the entire five-term window lies in the \(P\)-tail). Thus \(F_{(3)}(N)\ge\log M(N)-\log4\). Case 1 has already been excluded. This proves the inequality regardless of whether the running maximum at \(N\) is achieved by the newest term or by a much earlier one.

**Limsup and frequency consequences.** Write \(\gamma_p=\limsup_N F_p(N)/N\), and \(L_*=\max_{p\in P}\gamma_p\) (finite, since \(C_p(N)\le N\)). If \(L_*>0\), at least **three distinct primes** attain it. In fact the local inequality and \(\max_p F_p(N)\le\log M(N)\) imply \(\limsup_N F_{(3)}(N)/N\ge L_*\); if fewer than three primes attain \(L_*\), finiteness of \(P\) gives a uniform strict margin below \(L_*\) for all others eventually. No time-frequency limit is needed for this conclusion.

If additionally all time frequencies \(f_p=\lim_N C_p(N)/N\) exist and \(L_*=\max f_p\log p>0\), distinguish exactly the primes with \(f_p\log p=L_*\). A **leading event** at index \(n\) means \(a_n\) is a pure power of one of those primes. For a sufficiently late such event, \(\log a_n\ge (L_*-\epsilon)n\) while both preceding terms, if non-leading, have log at most \((L_*-2\epsilon)n\) for a suitably small uniform \(\epsilon>0\). This uses the finite gap to all lower singleton rates, the finite set of supports, and the mixed-support bound. The sum of both would then be smaller than \(a_n\), contrary to the eventual strict bound. Hence late successive leading events are at most two positions apart: for each late leading event some leading event lies in the previous two positions. Since they recur infinitely, their aggregate time frequency is at least \(1/2\). Here “time frequency” is a proportion of actual update/term positions, not a density among the values attained.

**No ultimate periodicity of the exact supports.** If the sequence of exact support sets were eventually periodic, there would be a finite tail pool and rational singleton frequencies. Section 4 shows infinitely many 2-powers, so \(f_2>0\) in that periodic word. Distinct primes cannot have equal positive rational multiples of their logs (clear denominators and use unique factorization). This contradicts the requirement of three top rates. It does not by itself rule out a finite pool with a nonperiodic support word, and the actual infinite-prime and surjectivity questions remain open.

## 4. Unconditional powers of 2 and 3, with index bounds

If \(d\)-eligible updates occur infinitely often, every fixed positive \(m\) with \(\operatorname{rad}(m)\mid d\) eventually occurs. Otherwise \(m\) would be a perpetual eligible unused candidate at those updates, so they would select distinct values strictly below \(m\), impossible. If \(m\ge3\) is initially unused, at most \(m-3\) distinct such choices are possible, since 1 and 2 are already used. Thus \(m\) is seen by the \((m-2)\)-th \(d\)-eligible update, if that many occur.

In any three successive updates there is an even sum. If a sum is odd the previous pair has opposite parity, so the selected term is odd. If the newer summand was odd, the next pair is already both odd; otherwise the next pair is even/odd, produces one more odd term, and the following sum is even. Consequently all powers of two occur; writing \(t_2(k)\) for the index of \(2^k\),
\[
t_2(k)\le 3(2^k-2)+2=3\cdot2^k-4\quad(k\ge2),
\]
because the first \(3(2^k-2)\) updates begin at index 3 and include the required \(2^k-2\) even updates. At \(k=1\), \(t_2(1)=2\) also meets the bound. The pure-power queue makes \(t_2(k)\) strictly increasing.

For consecutive \(k=j,j+1\) with \(j\ge1\), let \(u=t_2(j)\), \(v=t_2(j+1)\). The endpoints have opposite nonzero residues modulo 3. If some intervening actual term \(a_i\) is zero modulo 3, its update \(i\in[u+1,v-1]\) was 3-eligible. Otherwise there is an adjacent sign change between two terms \(a_i,a_{i+1}\), \(u\le i\le v-1\), giving the 3-eligible update \(i+2\in[u+2,v+1]\). Thus **each** interval \([u+1,v+1]\) of update indices contains such an update. Consecutive intervals share at most their common endpoint, and nonconsecutive intervals are disjoint. Up to \(t_2(k)+1\) there are therefore at least \(\lceil(k-1)/2\rceil\) distinct 3-eligible updates. In particular all powers of three occur. For \(m\ge1\) choose \(k=2\cdot3^m-4\ge2\); then \(\lceil(k-1)/2\rceil=3^m-2\), and the general cutoff just proved yields
\[
t_3(m)\le t_2(2\cdot3^m-4)+1\le 3\cdot 2^{\,2\cdot3^m-4}-3.
\]
The edge case \(m=1\) uses \(k=2\), exactly one required eligible update, and the inequality holds (in fact \(a_3=3\)).

The 2 and 3 statements separately do not prove infinitely many 6-eligible updates. Indeed the periodic residue word \((1,1,2,1,3,4)\) modulo 6 satisfies the two primes' local admissibility tests, has no two multiples of 2 or of 3 inside any length-three block, contains each required pure-power residue (2,4 for powers of 2; 3 for powers of 3) infinitely often, and has adjacent sums \(2,3,3,4,1,5\bmod6\), never zero. This is only a **countermodel to an inference from local modular rules**; it is not a trajectory of the actual least-unused recurrence, not a sequence of repeated positive values, and not a counterexample to occurrence of the mixed support.

## 5. Exact finite audit, scope and prior work

[Audit.js](Audit.js) has two exact BigInt greedy solvers: bounded exponent enumeration and an ordered, non-repeating support-monoid heap. Both reproduced 2,000 terms; 1,903 of those updates were additionally checked by a literal least-unused scan with radical sieve. The sum factors were obtained by bounded trial division with a mandatory exact-exhaustion condition; no residual used in this run required an unchecked primality assumption. [Audit.log](Audit.log) records 1,995 five-term windows and all the detected overshoots; 85 windows have neither an overshoot nor a large mixed-support value, and all have the required three pure bases. It checks the direct occurrence bounds for the observed pure powers and all 17 complete alternating-2-power intervals, including maximum overlap two, and independently verifies the modular word. These finite checks are not premises of the general proofs.

[OEIS A365642](https://oeis.org/A365642) already observes ordering within an exact support. Official main already contains R1.H1/H2 (positivity and injectivity). Its [R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a365642.R2.lean) uses positive density and prime-flow conditions, and the open [#328635](https://github.com/lefttosolve2/open-math-agents/pull/328635/files) uses individual prime witnesses plus directedness of observed supports; neither is a proof of full R1.H3 and these notes do not repeat those reductions. Main had no exact R1.H3 proof at preflight. No official submission, Lean or original stock run; surjectivity, the general mixed support problem, and exclusion of a finite prime pool remain unproved.
