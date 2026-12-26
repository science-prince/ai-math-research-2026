# Lower-memory verified even/odd residual checker

Lean 4.33.1 strict (trust=0, one thread, warnings as errors) gives EXIT0, no guard, 24.964 seconds. Peak sampled aggregate RSS 3,729,428 KiB compared with 4,058,504 KiB in V14, about 321 MiB lower. The 58 axiom-audit lines are byte-identical to verified V14. Generic row soundness and both actual adjacent-totient comparisons n=4531 and n=4543 remain checked.

The smaller source proves the odd-index prime modulo-4 condition directly in ZMod p with the Fibonacci sum-of-two-squares identity, coprimality of neighbors, and the already verified elementary characteristic-p Frobenius. This removes the separate heavy SumTwoSquares import without changing the statement or the treatment of small primes. It is preparation for the split residual batch; no additional rows, whole H2 result, or stock verdict are claimed in this packet.
