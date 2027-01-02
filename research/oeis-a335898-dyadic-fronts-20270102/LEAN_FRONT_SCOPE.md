# Local Lean exact-front induction: accepted conditional theorem

Lean 4.33.1 checked A335898DyadicFront.left_step in DyadicFrontStep.lean
with process EXIT0 (raw dyadic-front-v4-fixed.actual.log). The proof uses
only propext, Classical.choice and Quot.sound, and imports the previously
checked DyadicWord and DyadicTags modules plus two narrow tactics.
Its integer-recurrence hypothesis, positive terms, old left witnesses,
band separation, right cutoff bounds, and width residue are stated
explicitly. Under these hypotheses it proves the new endpoint recurrence,
the new four local values, and the inequalities required for the next step.
In particular it formalizes all the quotient and recurrence propagation
inside the critical collar, and does not use an external certificate as
an unchecked hypothesis.

The source ExactDyadicFront.lean is a staged wrapper, not a verified
theorem of the official sequence in this commit. The unchanged official
statement prerequisite compiled locally, but the 155-second whole
dependency attempt timed out during its next imported reduction before
the wrapper. See dyadic-exact-wrapper.v2.actual.log. The upstream
statement's unrelated placeholder proves nothing used by left_step;
left_step does not import the official statement at all. If testing the
wrapper, the acceptable final public theorem must itself be audited
for absence of sorryAx.

Public prerequisite pins (full Git blob SHA):

- S_oeis_a335898.lean: 6ca0e45b1775d9f50f52b2b1efc5fd812fd6ba32
- R_oeis_a335898_R1.lean: aa8e10b290a141dfc21b726829a4900ba23410f9
- R_oeis_a335898_R1_H1_R1.lean: a9fd9ac569d7beabe5bea23d3652410a1e07bf74

The dependency build used Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Compile DyadicTags,
DyadicWord, and DyadicFrontStep in reverse dependency order of their import
statements (tags first, then word, then front step), setting LEAN_PATH
to the directory containing the generated .olean files and the project's
cached dependencies. No unchanged original stock checker was run for this target.
