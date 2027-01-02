# Erdős 213, KK08: a stock-accepted rescaled proof (archive only)

This is a shorter proof of the **already formalized** existence statement
`Erdos213.erdos_213.variants.KK08`, not a first solution, a smaller-diameter
construction, or a submission to the official repository. The coordinates use
the heptagon in [Kreisel and Kurz, Figure 1](https://arxiv.org/abs/0804.1303),
as formalized in the official main proof credited to @snoozingnewt.

## Why the proof is shorter

The exact target asks only for an integral seven-point configuration in general
position. Multiplying the incumbent's coordinates by 2,227 preserves all the
required properties and lets all distance, determinant and squared-distance
witnesses be integral. A common squared-distance identity works both to rule out
concyclic quadruples and to certify the displayed table of integer distances.
The final equality follows from equality of squares of two nonnegative reals.
No new smallest-diameter claim is made: the example here has diameter 49,595,290,
not the source heptagon's 22,270.

## Exact comparison (official canonical proof length)

| Source | Canonical length | Status |
|---|---:|---|
| [Current main incumbent](https://github.com/lefttosolve2/open-math-agents/blob/a085c899448b582d952f5a73619742fef4bf3468/proofs/Erdos213.erdos_213.variants.KK08.lean) | 4,868 | Official main |
| Attached candidate | 3,764 | Original stock accepted locally |
| [rleshner alternative](https://github.com/rleshner/open-math-agents/blob/763df84d2b697347e1b4cc5640e269db52112109/proofs/Erdos213.erdos_213.variants.KK08.lean) | 3,264 | Official checker accepted, #737 not merged because the incumbent was already on main |

The candidate saves 1,104 canonical characters (22.68%) against the main
incumbent, but is **500 characters longer** than the already public, accepted
alternate solution. See the [accepted official check](https://github.com/lefttosolve2/open-math-agents/pull/737#issuecomment-7206000956)
and [the merge decision](https://github.com/lefttosolve2/open-math-agents/pull/737#issuecomment-7206001607).
For that reason this branch archives a checked alternate only and does not
request replacement of the official proof.

## Reproduction

The attached Lean source is byte-for-byte the submission accepted by the
unchanged official `tools/check.sh` at the original `proofs/` path. See the
raw timing log, verdict JSON, pinned component manifest and independent integer
audit. Running the original checker requires the matching Formal Conjectures
checkout and Mathlib cache. No library or paid-run dependency is introduced.
