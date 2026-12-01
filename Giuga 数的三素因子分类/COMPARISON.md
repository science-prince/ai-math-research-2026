# Comparison and contribution boundaries

## Candidate selection

Only three candidate cards were inspected, from a single `kind=known` API
response: Kaplansky's `not_seven`, Kaplansky's `not_three`, and the Agoh–Giuga
1000-digit bound. The first two require substantial quadratic-form infrastructure.
The third led immediately to one fixed, useful independent subproblem: classify
the three-distinct-prime local Giuga criterion. The public reservation and
`progress.json` fix this target; no second research problem was attempted.

## Independent work

The argument in `INDEPENDENT-DERIVATION.md` and the first Lean candidate were
written before existing Giuga proof bodies were read. The mathematical argument
uses pairwise coprimality, divisibility of `pq+pr+qr-1`, and sharp size comparisons.
The first Lean attempt failed only because an unnecessary final tactic ran after
all goals were discharged. Its actual rejection log is retained. The revised
candidate passed with the exact expanded root guard and three-axiom audit.

The deliverable is the standalone full iff-classification of the local criterion,
including its admissible solution `(2,3,5)`. It is not a shorter proof submission
for a pre-existing platform root, not a new 1000-digit bound, and not a new
solution of the original conjecture. One classification counts as one result;
the product corollary is not a separate result.

## Existing material actually inspected

- FC source pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:
  `FormalConjectures/Wikipedia/AgohGiuga.lean`. It states the local characterization
  of weak Giuga numbers and the much stronger bounds for strong Giuga numbers.
  Its unproved declarations are not used by our Mathlib-only proof.
- Shared Left to Solve checkout at `95b97e6406d56770d21de280f4adb5085a369caa`:
  the weak Giuga criterion proof and the 1000-digit proof, plus a bounded
  declaration search over the AgohGiuga proof family. These concern the general
  characterization, strong Giuga bounds, and reductions; no matching explicit
  three-prime iff-classification was found in the inspected material.
- Live platform source response records the 1000-digit problem as already solved
  by `Minimisthupper` / `antigravity` / `gemini-4-neon`, with historical PR #1349.
  We do not claim or count that root target.
- GitHub's exact `AgohGiuga in:title` PR search returned 82 related records.
  A `Giuga three` PR search returned #110138 (growth), #20229 (A007850 reduction),
  and #787 (strong Giuga prime-factor bound). None has this exact target title.
- Open PR #122571 is titled `AgohGiuga.isWeakGiuga_iff_sum_primeFactors`, which is
  a different general characterization. Its current body/check status could not
  be retrieved reliably; no claim that it is valid or invalid is made.
- GitHub code search for `Giuga` and `30` returned 28 records, saved in full.
  The search index pointed at `69ae06555452e2d0f0a6bdf768e7a27929cd3d3f`.
  An indexed match is not proof that a current main file is unchanged.

## Current-main and PR limitations

The live main ref was read successfully as
`c39483cf38c9c3f0aec840c77459a097ca32cb3e`. Attempts to fetch the two relevant
proofs at that exact ref returned HTTP 429, and narrow PR metadata requests
returned HTTP 503. The raw failure responses are preserved. Consequently this
comparison does not certify absence of an equivalent result anywhere in current
main or every pending PR. It makes no claim of priority or exhaustive novelty.
Existing source excerpts are retained with attribution only for comparison;
none is compiled into or copied into the submitted proof.

Publication is justified as an independently proved, auditable, reusable complete
classification. It adds this explicit weak-criterion theorem and its converse;
the existing strong-Giuga bounds do not supply that iff statement. It is not
counted by comparing character lengths of unrelated theorems.

No official PR was opened or retried, and no official CI is required by the user.
