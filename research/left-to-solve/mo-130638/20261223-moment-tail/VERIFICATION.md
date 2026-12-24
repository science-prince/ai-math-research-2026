# Verification

From this folder, run `bash replay.sh` (or pass the exact path of Lean
4.33.1 as the first argument). This rechecks SHA256SUMS, runs strict
Lean `--threads=1 --trust=0 -DwarningAsError=true` and compares the saved
axiom audit, then runs isolated exact Python `-I -B` and compares the log.

The 12 Lean declarations audit rational algebra: imaginary parts on
the cut, convex/concave tangent error, moment and two-node algebra,
envelope numerator/denominator, and exact finite coefficients.
Only propext, Classical.choice, Quot.sound occur. No added axiom, holes,
native evaluation or changed official statement. The paper proof is not
an end-to-end Lean theorem.

Python uses exact fractions, combinatorial coefficients and integer
dyadic interval rounding. It computes coefficients by elliptic
series quotient and an independent Landen recurrence, checks difference
symmetry and positive Hankel determinants, replays sharp finite
atomic-measure envelopes, and verifies against direct outward-rounded
MAGM iteration. The sample width ratio and its bounds are exact rationals; only its
illustrative decimal display is rounded. Analytic asymptotics
are proved on paper, not inferred from finite values.
