# Eight-element finite replay

The [checked archive](A259544-eight-mean-threshold-dec15.zip) extends the earlier finite lower-bound computation. It independently excludes all normalized sets of span at most 126 in two ways, proving the finite numerical bound `a(8) ≥ 128` by exact enumeration. One implementation also excludes every smaller span through 167 and finds a witness at span 168, reproducing the known OEIS value `a(8) = 169`. Normalized sets start at 0; translating by 1 makes the maximum positive element equal to span + 1.

The two methods are common-denominator mean keys with inherited pruning and reduced fractions with an unreduced search tree (no reflection or inherited candidate pruning). The parent replay verified both searches, the full-span result, an independent rational witness check, and Lean 4.33.1's independent check of the positive witness and arithmetic lemmas. The enumerative lower bound is not Lean-certified, and this does not close the official multi-index subproblem or prove a new value.

Archive SHA-256: `365468112edd745e89941a0588debd8b3d2946ab2f55677424824d3748e97d8a`.
