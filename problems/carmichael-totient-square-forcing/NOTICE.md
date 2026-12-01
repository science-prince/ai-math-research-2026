# Attribution and scope

The problem statement and `CarmichaelTotientFor` definition are from the Formal
Conjectures Authors, Apache-2.0, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The mathematical factor-exchange argument is classical. This work claims an
independent, shorter standalone Lean proof for the chosen square-divisibility
target. A stronger parameterized exchange theorem already occurs in current
main and related PRs. No new mathematics, first formalization, priority over
uninspected literature, or proof of Carmichael's conjecture is claimed.

Independent derivation and the first proof draft were recorded before reading
the existing H1–H3 solutions. The inspected H2/H3 baselines credit @JamesSlash
for the exchange construction and @ppleskov for its organization/shortening;
those credits are preserved in the verbatim comparison sources. Baseline
files are evidence, not part of this work's claimed proof contribution. The
stronger generic exchange argument compared here is by @steveDOTdigital in
PR #16221; its relevant helper closure is retained verbatim and reverified.

Original proof and supporting files: Copyright 2026 WZMStudio
(`science-prince`, GitHub id 94740898), Apache-2.0.

Mathlib is used under its Apache-2.0 license. All computations in the submitted
proof are kernel checked; no native decision procedure is used.
