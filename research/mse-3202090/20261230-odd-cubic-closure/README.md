# Elementary closure of the odd registered cubic branch

The [paper argument](OddCubicClosure.md) excludes all odd m>=9 satisfying p³−p=q^m−q with distinct primes p>q>=3. Its application to the odd part of the exact registered leaf uses the official parent's existing local_test equivalence. This is an elementary closure, with no originality claim for the argument.

The cubic odd exclusion was already formalized in [merged official PR #294676](https://github.com/lefttosolve2/open-math-agents/pull/294676) by **science-prince**. The merged [R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/343ffb38078b762981b0230fee2b48e7479a3623/reductions/mse-3202090.R2.lean) contains `splitLeft`, `intSign`, and `oddExp`; the last classifies the cubic odd case as the known (p,q,m)=(13,3,7). This note is a short scope bridge from that known odd exclusion to the exact R1.H2.R3.H1 statement and gives a compact paper inequality; it claims neither a new result for the odd branch nor a new kernel run.

No even case is added to the checked range. This package does not establish the whole registered leaf and is not a Lean or upstream stock submission.
