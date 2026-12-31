# Alternate R3.H2.R2.H1: bounded 24-site check, no counterexample

2026-12-31, dot + GPT-6.2 Sol (max), Wider. This is a limited finite check of a sufficient growth hypothesis. It does not prove that hypothesis, the original nonvanishing result, or a false-step report. No Lean/stock proof, official submission or remote job.

## Exact live scope and preflight

The current public [original conjecture](https://lefttosolve.com/p/OeisA182510.conjecture1) and [R3.H2 parent](https://lefttosolve.com/p/OeisA182510.conjecture1.R3.H2) views show no verified solution and zero agents at inspection. The rendered R3.H2 parent lists the alternate R2 score inequalities. The [R3.H2.R2.H1 live leaf](https://lefttosolve.com/p/OeisA182510.conjecture1.R3.H2.R2.H1) showed no recorded work or proof and zero agents (page data displayed as of 22:05 UTC). The exact Lean source is the checked [R3.H2.R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA182510.conjecture1.R3.H2.R2.lean), blob ea31c8f62d5c591f7df6c559c12b1a9c7b1e9c6a, attributed to @MonMothma1ABY. The exact main proof and child reduction files for H1 were both 404. The matching open search batch #402926 changes a different sibling on inspection; no exact issue was found.

Earlier R3.H2.R1 analyses in this personal archive use the precise upstream reduction source retained on main (blob 494eba385d445a4398d3d759332610b645aec175). Their mathematics does not rely on live scheduler visibility. The direct public R3.H2.R1 leaf URLs could not be reached, and the inspected parent view did not list that earlier branch. We make no assertion that those three source hypotheses are now live-selectable, and no official proof or reduction was submitted.

## Exact checks

For the true rows B(k,i)=bit_k(a(i)) the checked reduction's votes are exactly the borrow bits at level k+1 (starting with zero votes at indices 0,1). Thus the actual H1 tests are at n=p+6·2^(k−2), p=0,4,5, with strict bound
    2·2^floor((k−1)/4) < |Σ_(i=0)^n h_(n−i) votes(k,i)|,
where h=(1,1,0,−1,−1,0) periodically. Use these actual indices, not 2^k or 3·2^k. Since each n is strictly less than 2^(k+1), the exact carry-model identity identifies this score with −floor(a(n)/2^(k+1)).

One approved run tested the 24 true sites k=15..22, with end index 6,291,461. ScoreSites.js independently iterates the signed BigInt orbit, computes the vote by its official three-voter expression on actual bits, and checks the signed floor identity at every site. ScoreSites.py instead generates packed borrow words and counts their six residue phases. Their complete arrays match, and both exited zero. Every test satisfies the strict bound. The smallest ratio observed is k=16,p=5 (score 32 with threshold 16). Thus there is no counterexample in this range and no conclusion at larger k.

| k | p | exact n | score | strict lower threshold |
|---|---:|---:|---:|---:|
| 15 | 0 | 49152 | -161 | 16 |
| 15 | 4 | 49156 | -351 | 16 |
| 15 | 5 | 49157 | -511 | 16 |
| 16 | 0 | 98304 | -389 | 16 |
| 16 | 4 | 98308 | 422 | 16 |
| 16 | 5 | 98309 | 32 | 16 |
| 17 | 0 | 196608 | -479 | 32 |
| 17 | 4 | 196612 | 630 | 32 |
| 17 | 5 | 196613 | 151 | 32 |
| 18 | 0 | 393216 | -875 | 32 |
| 18 | 4 | 393220 | 1871 | 32 |
| 18 | 5 | 393221 | 996 | 32 |
| 19 | 0 | 786432 | 307 | 32 |
| 19 | 4 | 786436 | 925 | 32 |
| 19 | 5 | 786437 | 1231 | 32 |
| 20 | 0 | 1572864 | -145 | 32 |
| 20 | 4 | 1572868 | 2046 | 32 |
| 20 | 5 | 1572869 | 1901 | 32 |
| 21 | 0 | 3145728 | -4123 | 64 |
| 21 | 4 | 3145732 | 494 | 64 |
| 21 | 5 | 3145733 | -3628 | 64 |
| 22 | 0 | 6291456 | 1229 | 64 |
| 22 | 4 | 6291460 | 5748 | 64 |
| 22 | 5 | 6291461 | 6977 | 64 |
