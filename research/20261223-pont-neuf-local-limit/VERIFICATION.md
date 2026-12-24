# Reproduction and limits

Use ./replay.sh with LEAN pointing to the pinned Lean 4.33.1 executable.
The script uses strict trust 0, warning-as-error, a single thread, and
isolated Python. The retained logs were produced by an actual local run,
not by assumed compilation or notation checks.

Lean checks eleven declarations and each transitive axiom set. They
prove inverse translation after adding/removing any list of chosen
thresholds, preservation of colored coordinate context, and exact
weighted-degree shifts. In particular the fixed-degree threshold
bijection is not limited to the numerical replay range. Only propext
and Quot.sound appear in the final audit. There are no admitted proofs,
new axioms, or trusted native computations.

Python independently derives ranks by a coin recurrence and direct
partition enumeration; then derives 161 degree coefficients by both
Euler logarithmic differentiation and binomial block multiplication.
An independent enumeration of 30,243 monomials in degrees 0–24 checks
350 factorial moments, 200 exponent caps, and 150 joint threshold
shifts. In the retained log, zero-count joint cells and nonzero cells
are both included; the assertions compare exact integers. No finite
experiment verifies the asymptotic results, which are paper proofs in
PROOF.md rather than formal consequences of Core.lean.
