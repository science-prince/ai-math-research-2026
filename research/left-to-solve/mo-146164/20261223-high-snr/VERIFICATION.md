# Verification

Reproduce with:
    bash replay.sh ../toolchain/lean-4.33.1-linux/bin/lean

The frozen successful Lean execution used Lean 4.33.1, stdin, one thread, --trust=0 and -DwarningAsError=true. The thirteen audits in LEAN.log list only propext, Classical.choice, Quot.sound. They certify exact rational 2-by-2 parallel/precision and resolvent numerators, same-index variance algebra, and second-order recurrence/summation identities, not general Hermitian operator limits or analytic estimates. No unsupported declarations are used.

The Python replay is separate code using fractions.Fraction and independent Gauss–Jordan inversion. It checks 720 fully enumerated pilot-power events for 24 dense positive rational matrices (including 540 with zero power), 132 remainder forms, 3,456 rational half-line Green recurrence fixtures, 24 exact sums with their analytic geometric tail, and 355 rational small-log brackets. It uses neither sampled Gaussian pilots nor a fit; the matrix comparisons are on exact finite discrete measures.

The full all-dimension estimate and analysis are proved on paper in PROOF.md. Replay verifies the frozen source/receipt hashes and compares fresh checker outputs to the logs. This is not a stock official run for the different registered finite approximation theorem.
