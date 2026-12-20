# Erdős 1020, Value01 row 9: explicit improvement inside the open H2

## Exact assignment and result

The [live exact H2](https://lefttosolve.com/p/Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2) asks, on writing (s=k-1), for the Erdős matching conjecture upper bound when (rge5, 40le sle299, n>r(s+1)) and (2n<2s+3(r-1)s). The checked parent [PR #257312](https://github.com/lefttosolve2/open-math-agents/pull/257312) proves the all-rank star bound on the complementary side (2nge2s+3(r-1)s) (5B); that result is not counted as progress inside this H2. Its 5C result is restricted to (sge300) and is not applied to this H2.

**Paper theorem using the previously accepted bucket step.** For every (rge3, 40le sle299), set (a_s=1443+lceil1560/s
ceil). If
[
 nge N_{mathrm{new}}(r,s):=s+leftlceilrac{a_s s(r-1)}{1000}
ight
ceil ,
]
then (f(n;r,s+1)=inom nr-inom{n-s}r). Here (1449le a_sle1482) across the explicit (s)-range. This proves the stated **slice** of H2 as a mathematical implication of the earlier checked combinatorial lemmas. It does not prove all of H2.

The newly covered H2 window is the inclusive interval
[
 [N_{mathrm{new}}(r,s),,s+lfloor(3s(r-1)-1)/2
floor].
]
It has at least two integers for every (rge5) and (40le sle299). The endpoint arithmetic, rank induction relative to its exact combinatorial premises, and the global binomial-ratio premise were replayed in the local Lean kernel; the stock OMA bridge/CI was not replayed.

| r | k | Newly covered n |
|---:|---:|:---|
| 5 | 41 | 278–279 |
| 5 | 300 | 2033–2092 |
| 10 | 300 | 4199–4335 |

For illustration only, among (5le rle64) and (41le kle300), summing these integer interval lengths yields 4,185,208 of 43,738,500 H2 parameter triples (9.57%). There is no bound on (r) in the theorem, and the reported fraction pertains only to that display window.

## Why the certificate covers unbounded rank

Use (ell=r-1), (y=n-(s+1)), and write ((x)_t=x(x-1)cdots(x-t+1)). The numerical gate in the previously checked bucket step is
[
 ell(s+1)inom yell le ((2ell+1)s+ell)inom{y-s}ell .
]
Since (yge s+ell), the binomial ratio transposes:
[
 rac{inom yell}{inom{y-s}ell}
   =rac{(y)_s}{(y-ell)_s}.
]
This leaves precisely (sle299) factors even when (ell) is unbounded.

For a rank block ([L,U]), the generator sets (z=lfloor a_s s L/1000
floor-1). If (ellge L) and (1000(y+1)ge a_s sell), then (L(y+1)geell(z+1)). For (0le i<s), subtracting the corresponding offsets gives (ell(z-i)le L(y-i)), hence
[
 rac{y-i}{y-ell-i}lerac{z-i}{z-L-i}.
]
All denominators are positive under the checked domains. Multiplying these inequalities shows the ratio is no larger than the anchor ratio ((z)_s/(z-L)_s). The allowed ratio
[
 rac{(2ell+1)s+ell}{ell(s+1)}
  =rac{2s+1}{s+1}+rac{s}{ell(s+1)}
]
decreases with (ell). Thus a finite block needs one check against its last rank (U); an infinite tail needs one check against the limit ((2s+1)/(s+1)).

The generator uses exact integers throughout. For the anchor ratio (A/B=inom zs/inom{z-L}s), define (g=(s+1)A-(2s+1)B). If (gle0), the same anchor certifies all remaining ranks. Otherwise the rightmost rank it certifies is (lfloor sB/g
floor). Start each next block at (U+1). Across 260 values of (s), this yields 2,378 blocks, including 260 true infinite tails. Tail starts range from 368 to 127,103; those are **starts**, not maximum verified ranks. Lean checks every block comparison itself using ordinary `decide` and proves propagation symbolically. Neither the generator nor a maximum-rank assumption is trusted in the theorem.

## Hypergraph deduction on paper

The previously accepted [PR #253626](https://github.com/lefttosolve2/open-math-agents/pull/253626) supplies `BucketChebyshev.erdos_gallai_star` and `BucketChebyshev.bucket_chebyshev_step`. Let `Good n r` mean the direct star cardinality bound on all (r)-uniform hypergraphs on (n) vertices with no (s+1) disjoint edges. When (r=3), the new threshold implies (5s+3le2y), so the graph bound gives `Good y 2`. The threshold implies (ygeell(s+1)). For the higher-rank induction, the new threshold gives
[
 1000yge a_s s(r-1)-1000 ge 1000s+a_s s(r-2)
]
because (a_s sge1000(s+1)). Hence the previous rank at (y) also satisfies the new threshold. The exact binomial gate and the accepted bucket step prove `Good n r` in both cases. The extremal-number upper bound follows by `Support.Shifting.f_le_forall`; the accepted star lower bound `Support.part2` gives equality. The local proof `E1020.star_induction` encodes this induction with the two combinatorial premises explicit. `stock/OMAAdapter.pending.lean` is an unrun adapter draft with an `H2Remaining` below the new bound, not a completed or submitted proof.

## Limitation and route forward

This bucket gate cannot reach the crossover merely by changing its numerical estimate. The case ((r,k,n)=(5,41,224)) lies in H2. The clique size is 2,802,350,040; the star sizes at (n=223,224) are 2,774,119,998 and 2,829,198,008 respectively. At (n=224) the actual bucket gate would require (7,414,914,780le6,079,413,340), which is false. This is a **counterexample to the sufficient gate**, not a counterexample to H2 or the Erdős conjecture. The exact gate failure also has a local Lean proof. Reaching the two central (n)-values likely requires a different matching argument.

The recent [large-n preprint](https://arxiv.org/html/2612.23446v1), [large-s preprint](https://arxiv.org/html/2612.23585v1), and [rainbow preprint](https://arxiv.org/html/2612.27190v1) state asymptotic results using unspecified (n_0,s_0,K); these are not a proof covering every concrete parameter in this H2. The [fixed-r large-s preprint](https://arxiv.org/html/2610.16203v2) has the same issue. The [published Kolupaev–Kupavskii near-perfect range](https://arxiv.org/html/2206.01526) requires (s>101r^3); the [recent checked explicit-threshold near-perfect preprint](https://isitsolved.com/journal/2612.01477/explicit-finite-thresholds-for-the-near-perfect-erdos) covers a separate, much smaller clique strip on the low-vertex side. None is used as a claim that all of H2 is already solved. No claim is made here of publication-level novelty against every alternative regime in the literature.

## Reproduce

Run `LEAN_BIN=/path/to/lean ./replay.sh` with Lean 4.33.1 and Python 3. The replay needs only the Lean distribution, not Mathlib, and writes temporary objects outside the package. The untrusted finite block data are in `certificate/Anchors*.lean`; `generate.py --verify` independently reconstructs those bytes. `verify_math.py` also checks the sample crossover and performs independent exact endpoint and small-rank arithmetic. See `REPLAY.log` for each kernel axiom audit. All actual local proof modules contain no placeholder proofs, native decide, or custom axioms.
