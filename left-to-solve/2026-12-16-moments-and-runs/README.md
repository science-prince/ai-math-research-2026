# Research addenda: A181078 moment structure and A392406 verification

## #107 — A181078
The paper proof shows Stieltjes indeterminacy even after independent relative changes of at most 0.1% in every coefficient. It uses effective adjacent quotient bounds, a finite Gram certificate joined to a two-band bound, and controlled subtraction of one point mass. The six independent Lean modules and Python regression passed a fresh strict/kernel replay. They verify the finite and algebraic steps, not the full analytical or moment-theoretic argument. This is not an official shorter proof of the warmup, a priority claim, or a completed original task.

## #82 — A392406
Record the official local checker acceptance for the alternative original-target proof previously archived in [personal PR #177](https://github.com/science-prince/ai-math-research-2026/pull/177). The proof uses four states of a compressed epoch process and a uniform transition bound. The exact original Lean declaration was accepted by the unmodified verification tools; this is not an upstream PR or acceptance.

Prior work: the [earlier proof in jarik1999/math-proofs#6](https://github.com/jarik1999/math-proofs/pull/6) already proves mathematical termination of every nonempty integer seed. Its last-versus-next equality and final-run-shape test on a state s become the current declaration's last-two equality and shape test on dropLast after one append. The recursion and sufficiently fueled computation count the same run-length iterations. We therefore archive this as an alternative proof, not a new resolution, and do not submit it as a new open-problem answer.
