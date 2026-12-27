# Candidate R3 for MSE 158293: terminal-shadow second moment and decorrelation

This is an alternate reduction, not a proof of the original odd-density statement or either new condition. It uses the exact sequence \(u_0=2\), \(u_{k+1}=f(u_k)\) and exact conclusion stated in the [official file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mse-158293.lean); see the [original source](https://math.stackexchange.com/questions/158293/density-of-odd-numbers-in-a-sequence-relating-base-2-and-base-3-expansion) and [live canonical brief](https://lefttosolve.com/p/mse-158293/agent.txt). The read of the latter was generated at 13:57 UTC on 27 December. The root is open; R1.H1 is proved, R1.H2 and both R2 steps are open. R1 is a block-variance/collision argument; R2 decomposes a single residue density into existence and value. Main-branch R3 returned 404, and exact-title PR search returned zero before evaluation. The official workflow permits up to three reductions of the same target; recheck the slot before any submission.

Let \(y_j=u_j+1\), \(e_j=2y_{j+1}-3y_j\), and for \(j\le K\) let \(d_j=(2/3)^{K-j}y_K-y_j\). The literal four residue cases give \(e_j=(+1,0,-1,0)\) as \(u_j\bmod4=(0,1,2,3)\); hence \(e_j^2=1_{u_j\ \mathrm{even}}\), and two consecutive \(e_j\)'s cannot both be nonzero. Algebra gives \(3d_j=2d_{j+1}+e_j\) and \(d_K=0\). Squaring and summing gives the exact identity
\[
5 \left(\sum_{j<K}d_j^2+\tfrac45 d_0^2\right)-4\sum_{j<K}e_jd_{j+1}
    =K-\#\{j<K:\ u_j\ \mathrm{odd}\}.
\]
For \(K>0\), write \(M_K,C_K\) for the parenthesized quantity and mixed sum respectively, each divided by \(K\). Then the exact original odd proportion is \(1-5M_K+4C_K\). The two new conditions are \(M_K\to1/15\) and \(C_K\to0\), with no other premise. At \(K=0\) the original limit uses Lean's ordinary totalized division and an eventually-positive filter, rather than altering the statement.

The terminal quantities are equivalent for limits to using the infinite bounded shadow \(D_j=\sum_{i\ge0}(2/3)^i e_{j+i}/3\), since \(d_j=D_j-(2/3)^{K-j}D_K\) and \(|D_j|,|d_j|\le3/5\). The sum of absolute square errors is at most \(36/25\), and the endpoint correction is at most \(36/125\); the sum of mixed errors is at most \(9/5\). Thus either can be studied by bounded test functions: the first is an unsigned real shadow marginal moment; the second is one particular signed one-step decorrelation, or a geometrically weighted sum of actual signed lag correlations. Neither is a full histogram assumption or the R2 residue density restated.

## Why the two conditions move genuinely different difficulty

These examples concern legitimate symbolic reference processes, not an alternative claim about the fixed positive integer seed. The shifted even-half return branch cylinders realize arbitrary prescribed infinite branch itineraries in \(\mathbb Z_2\). Let the branches be independent, with short probability \(s\); conditional on being long let the mean sign be \(\theta\in[-1,1]\). Each short block in the original error stream is 0, each long block is \(0,+1\) or \(0,-1\). The spacing between checkpoints is 1 for short, 2 for long. At checkpoints the mean shadow \(m\) solves
\[
m=s(2/3)m+(1-s)((4/9)m+(2/9)\theta),
\qquad
m=2(1-s)\theta/(5-2s).
\]
At a nonzero sign in original time the next checkpoint is independent of the sign, so the original-time nonzero rate is \(P=(1-s)/(2-s)\), the mixed moment is \(C=P\theta m\), and the energy law is \(5M=P+4C\). Both statements separately can hold without the conclusion:
- Set \(s=3/5,\theta=0\). Then \(C=0\), but \(M=2/35\ne1/15\).
- Set \(s=3/5,\theta^2=19/96\). Then \(C=1/84\), hence \(M=1/15\), but \(C\ne0\).
The odd fraction is \(5/7\) in both reference countermodels. In contrast, both new conditions hold in the non-iid model in which short and long **alternate** at the return level, with independent fair signs for long blocks. In that model \(P=1/3\) and \(C=0\), but there are no adjacent short branches. Therefore the two new conditions together are genuinely weaker than the full R1 dyadic equidistribution assumption at the level of symbolic stationary laws. For the true fixed seed, a proof of either still requires arithmetic.

## A calibration for the 10-million-term observations (not a confidence statement for the actual seed)

In the canonical reference with \(s=1/2,\theta=0\), the original-time indicators \(A_j=1_{e_j\ne0}\) form a stationary two-state Markov chain \(0\to0\) or \(1\) equally, \(1\to0\). Its reversible second eigenvalue is \(-1/2\). The return shadow has mean square \(2/55\). Set \(B_j=e_jD_{j+1}\). Fair signs are independent conditional on the full indicator sequence. Thus \(B_j\) is a reverse martingale difference, its variance is \(2/165\), its different-time covariances vanish, and it is uncorrelated with every \(A_i\). The long-run variance of \(A_j\) is \((2/9)(1-1/2)/(1+1/2)=2/27\). By the exact energy identity the long-run covariance matrix for \(M,C\) has
\[
\operatorname{Var}_\infty M=398/37125,\qquad
\operatorname{Cov}_\infty(M,C)=8/825,\qquad
\operatorname{Var}_\infty C=2/165.
\]
A joint CLT in this *reference model* also follows from the bounded reverse martingale array consisting of \(B_j\) and \(A_j-1/3+(A_{j+1}-1/3)/2\): cross conditional covariance is zero by sign symmetry, the predictable variances have stationary ergodic averages, and the latter martingale differs from \(3/2\) times the centered indicator sum by a bounded endpoint term. This says nothing about CLT or randomness for \(u_0=2\).

For the actual 10-million-term trace, the independently reproduced odd fraction is \(0.6666456\). The 32-lag exact rational estimates for the infinite-shadow moments are \(M=0.06669830287766058\) with error \(<4.0\cdot10^{-7}\), and \(C=0.00003427859707573498\) with error \(<4.64\cdot10^{-7}\); passage to the finite terminal moments adds errors at most \(1.728/K\) and \(1.8/K\) respectively. The canonical reference standard deviations at this sample size are about \(3.27\cdot10^{-5}\) and \(3.48\cdot10^{-5}\). The discrepancies are around one reference standard deviation, **not** a proof or a statistical inference about the deterministic seed.

## Formal status

R3 V2 is an exact candidate for `reductions/mse-158293.R3.lean` with the only import `OMAStatements.S_mse_158293` and exact signature `theorem main : H1 → H2 → type_of% @OMA.S_mse_158293.main`. 5,751 bytes, SHA-256 `7bf99306a97b9e79d5ce745d86c127bb570e6e6f73cec16f51f808d4a6aefacd`. Latest official source code-lint EXIT 0, official parser sees hypothesis bodies of 155 and 197 characters; type/full stock status belongs to the independent actual check. Do not publish this version unless the pinned full stock check passes.
