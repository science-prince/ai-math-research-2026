# Sharp rigidity and a natural-density law for A341516
## Queue #81, 2026-12-24

Original source: OEIS A341516, its factor encoding A156552 and inverse A005940 with the zero-offset convention. Prior local `forward/PROGRESS.md` and `forward/Upper.lean` proved the global one-step bound 3/4, credited here and included verbatim; `recovery81/ENVELOPE.md` treated the inverse envelope, not the near-maximal forward ratios. No new live registry or competing-PR check; no priority, general Collatz convergence, stock proof, or filing claim.

Write p_j for the j-th prime. Let a(n)=D(T(E(n))), where E encodes sorted prime factors into binary as in §1, D=E⁻¹, and T(w)=w/2 for even w and (3w+1)/2 for odd w. Let ℱ be the integers n=2 p_{j_1}⋯p_{j_m} with 3≤j_1<⋯<j_m; m=0 is allowed.

**Results.**
1. Outside ℱ, for n≥2, a(n)/n²≤3/8, sharply as a limit along n=4p_j. Inside ℱ,
   `a(n)/n²=(3/4) ∏_{i=1}^m (p_{j_i-i}/p_{j_i})²`.
   In particular any values higher than the sharp cutoff must have squarefree odd part excluding 3, and approach 3/4 precisely when the sum of the displayed logarithmic prime gaps tends to zero.
2. The set of accumulation values of a(n)/n² is the entire [0,3/4]. A single family with consecutive prime indices suffices, using no short-interval estimate for primes.
3. ℱ has natural density d=1/(4ζ(2)). Uniformly sampling n≤X conditional on n∈ℱ, the ratio tends in law to (3/4)e^(−2D), where independently select each prime p≥5 with probability 1/(p+1), order the chosen indices j_i, and put D=∑ log(p_{j_i}/p_{j_i-i}). This positive product law is atomless with full support [0,3/4]. Each open interval contained in (3/8,3/4) therefore has positive natural density for the original sequence.
4. For the fitted threshold (3/4)e^(−2t), as t→0+, the natural density over all n of ratios strictly above it is asymptotic to **e^(−γ)/(2 log(1/t))**. This is a genuine double-limit statement: first n-range goes to infinity at fixed t, then t tends to zero.

## 1. Finite carry rigidity

For a list of factors with indices j_1≤⋯≤j_r (multiplicities), E(n)=∑_{i=1}^r 2^(j_i+i−2). In the inverse scan low bit first, zero advances prime index by one and one appends its current prime. High trailing zeros never matter. In particular if E(n) is even, the odd input n≥3 only has its factor indices shifted down by one by T, so a(n)≤n and a(n)/n²≤1/3. For E(n)=1+2z, remove its lowest bit (factor 2); output 3z+2. Let j,k be the current input and output prime indices, and c∈{0,1,2} the carry, initially j=k=1,c=2. In a bit b, emit 3b+c mod 2, and take new carry floor((3b+c)/2).

Reuse the prior exact archived potential F_c:
```
F_0=9^max(k−j,0)
F_1=p_k 9^max(k−j−1,0)
F_2=p_{k+1} 9^max(k−j−1,0).
```
In reachable states the established invariant is j,k≥1, k+2≤2j at c=0,1, and k+1≤2j at c=2. Every bit's factor (emitted prime or 1) times next potential is at most current potential times square of consumed prime or 1. At termination the final carry emits at most the potential. These are the prior bounds, formally replayed here. Their elementary prime comparison p_{2j}≤3p_j is justified in the old proof by Rosser–Schoenfeld's explicit estimates and small cases. For reproducibility the old scalar assumptions in `Upper.Hyp` remain explicit, and the appended Lean proof does not pretend to formalize PNT or the Rosser–Schoenfeld estimates.

Call an input one in carry 1 or 2 bad. Before a first bad one, k≤j (initial equality; the only transition raising k−j is a bad 1 in carry 1). At carry 2 the potential does not change across an input one, and the emitted factor p_k is at most p_j²/2. At carry 1, the bad bit emits zero and changes potential from p_k to p_{k+2}, with p_{k+2}≤3p_k and j≥2 so p_j²≥9. Thus a first bad one costs at least half the preceding bound. All later factors obey the old upper bound, starting from F_2=3 and remembering the removed factor 2. This proves n∉ℱ gives at most 3/8: the absence of bad bits exactly forces the tail after the removed low one to begin with two zeros (except the all-zero suffix), then to have isolated ones with at least one zero between successive ones. This is equivalent to the displayed ℱ factorization.

In the good case the initial two zeros emit a zero and a one, giving the factor 3, and reach input index 3, output index 2, carry 0. Each subsequent isolated one and its following zero emit two ones at the same output index; if the word ends at that one, its carry emits the second one. The i-th such one has output index j_i−i, since each pair consumes one more zero than it emits. Consequently a(n)=3∏p_{j_i−i}². For n=2^e p_j with j≥3, the initial run gives e−1 output ones at index 1 and then the same isolated profile; hence a(n)=3·2^(e−1)p_{j−1}². At e=2 the ratio tends to 3/8 since p_{j−1}/p_j→1. Lean's `Rigid81.rigid` proves the implication from the strict cross-multiplied inequality; `profile_replay` and `profile_shape` are exact list proofs, `sharp_secondary` is the exact e=2 comparison family. The code does not formalize the embedding of actual primes into the generic hypotheses or analytic results below.

## 2. All accumulation ratios

For indices J,J+1,…,J+m−1 one obtains the exact ratio
`R(J,m)=(3/4)∏_{r=0}^{m−1}(p_{J−1}/p_{J+r})²`.
For any y∈(0,3/4), choose the least m≥1 with R(J,m)≤y. It exists since every factor is at most (p_{J−1}/p_J)²<1. For every fixed δ>0, with m=⌊δJ⌋, the last ⌊δJ/2⌋ factors are bounded strictly below 1 for all sufficiently large J; this uses p_n∼n log n, at fixed index multiples. Thus the least m satisfies m/J→0. Its last multiplier tends to 1 by the same prime asymptotic at indices J−1,J+m−1; the crossing ratio tends to y, and the integer inputs diverge. The endpoints follow by choosing odd prime inputs for 0, and m=1 for 3/4, with the global upper bound excluding any other limits.

## 3. Limit law, atomlessness, and support

The elementary density of the constraints v₂(n)=1, 3∤n and p²∤n for p≥5 is
`(1/4)(2/3) ∏_{p≥5}(1−p^(-2))=1/(4ζ(2))`.
Indeed finite constraints have the stated product by CRT, and truncating constraints from index J onward costs density at most ∑_{j>J}p_j⁻² by the union bound, uniformly in X. For any specified finite pattern of the odd prime divisors in ℱ, the same calculation yields independent inclusion probabilities q_j=1/(p_j+1), since (p⁻¹−p⁻²)/(1−p⁻²)=1/(p+1).

For j≥3, let I_j mark selection and S_j=∑_{i=3}^j I_i. Define the finite cutoff deficit
`D_J=∑_{3≤j≤J:I_j=1} log(p_j/p_{j−S_j})`.
The following uniform tail estimate justifies letting J→∞. Set r_j=⌊√j⌋. If S_j≤r_j, the total expectation past J is bounded by ∑_{j>J}p_j⁻¹ log(p_j/p_{j−r_j}) in both independent and finite integer models (in the latter bound measure over all n≤X with the good-event indicator before dividing by its probability). Write g_k=log p_k−log p_{k−1}. After interchanging nonnegative sums, a fixed g_k is used by j≥k with j−r_j<k, hence by O(√k) values j; each weight is ≤1/k, and k≥J/2 for large J. Over dyadic blocks [M,2M) the sum of g_k is O(log M), using p_k∼k log k. The resulting sum is O(log J/√J).

For large shifts S_j>r_j with I_j=1, the pointwise bound on the actual log ratio is log p_j. On the good set, I_j I_i is bounded by the joint divisibility event by distinct primes, of finite integer probability ≤1/(p_j p_i). Markov's inequality applied to S_j−1 after multiplying by I_j thus bounds this contribution by
`∑_{j>J} (log p_j)/(p_j(r_j−1)) ∑_{i<j}1/p_i = O(log²J/√J)`.
This also holds for independent I_j, with the same joint upper bound. Therefore the independent deficit D exists and is finite almost surely (and in L¹), and the finite conditional distributions converge by finite cutoff and uniform error in the first moment. One can use bounded Lipschitz test functions, since x↦(3/4)e^(−2x) is Lipschitz on x≥0. No unproven finite-uniform independence is invoked for prime pairs.

Adding any marked index lowers the positive product strictly: it creates a factor <1 and weakly lowers all later factors by increasing their rank. To rule out atoms, realize I_j=B_j C_j by independently gating fair bits C_j with Bernoulli(2q_j) gates B_j. Condition on the outside coordinates and the gates for a finite prefix. For any fixed positive product value the set of active fair-bit patterns realizing it is an inclusion antichain; positivity of all these finite choices holds almost surely by the finite choice probabilities and the almost-sure product finiteness. The conditional probability is at most 2^(-m) binom(m,⌊m/2⌋)=O((m+1)^−1/2) by Sperner for m active gates. By divergence of the prime reciprocal sum and independence, m tends to infinity almost surely. Dominated convergence rules out each atom; value zero is already excluded almost surely.

For support, the finite products in §2 approximate any chosen interior value. Fix one such finite pattern and condition additionally that none of the subsequent indices through K are selected. This event has positive probability for each finite K. For its tail beyond K, the preceding small-shift and joint-divisibility bounds apply with S_j now the sum of a fixed finite count plus independently marked indices after K; for K sufficiently large the fixed count is at most r_j/2, so the same bounds (with an absolute constant factor) tend to zero. Markov then makes positive probability of an arbitrarily small further deficit. This proves full support, with zero and 3/4 included as endpoints of the closed support. Outside ℱ no ratio exceeds 3/8, so multiplying the conditional law by d gives the natural density in every interval contained in the upper band, by atomlessness at its boundaries.

## 4. Sharp near-maximum density

Fix small t>0 with (3/4)e^(−2t)>3/8. The desired density is d·Pr(D<t). If j is the first selected index, then D≥log(p_j/p_{j−1})≥2/p_j (all relevant primes odd). Thus D<t requires no selected prime p≤2/t. By Mertens' prime product theorem,
`∏_{5≤p≤x} p/(p+1) ∼ 2ζ(2)e^(−γ)/log x`:
use (1+1/p)⁻¹=(1−1/p)/(1−1/p²), omitting p=2,3 whose p/(p+1) factors multiply to 1/2. This is the upper bound of the claimed order and exact constant.

For the matching lower bound, forbid every selection through index J=ceil(t⁻¹ log⁵(1/t)). Conditioned on this event, future selections remain independent. Conditional on I_j=1 for j>J, E(e^{S_j})≤ e exp((e−1)∑_{i<j}q_i)≤C j^{e−1}; hence with r_j=ceil(log²j) the probability of S_j>r_j is O(j⁻⁴). Its total expected log-deficit contribution is negligible, using log p_j=O(log j). The charging of gaps in §3 now uses O(log²k) possible indices per g_k, since j−r_j<k≤j implies j≤2k and j−k=O(log²k). Its sum is O(log³J/J) by dyadic blocks. Consequently E(D | prefix absent)=o(t) and Pr(D<t | prefix absent)→1. The absent-prefix event has probability asymptotic to 2ζ(2)e^(−γ)/log p_J, with log p_J∼log(1/t). Squeezing and multiplication by d gives e^(−γ)/(2 log(1/t)).

## Evidence boundaries

The appended Lean and imported archive source run with kernel trust zero, no unavailable libraries, warning-as-error and only the standard axioms. The exact numerical replay separately factors integers, uses literal bit arithmetic and a carry-run machine, verifies the good prime formula and cutoff, exhausts all short binary words, verifies edge crossing witnesses, checks a literal CRT scan, and computes a finite conditional law by exact rational weights. The analytic proofs rely on classical PNT, Mertens, and Sperner and are not end-to-end formalized. A finite law table is **not** a claimed evaluated infinite distribution, and the assertions do not answer the long-term Collatz orbit conjecture.
