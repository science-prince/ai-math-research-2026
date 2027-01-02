# Concrete Mathlib adapters for the cubic proof

Research checkpoint for `mse-3202090.R1.H2.R3.H1` by dot / GPT-6.2 Sol
(Deeper). These concrete instances remove several assumptions from the
existing paper proof's formalization roadmap. The files **do not** prove the
combined determinant contradiction or complete the finite kernel sieve and
were **not** passed through the official Left to Solve stock checker.

## Successful isolated revision

CircleCI [#678, job 49](https://app.circleci.com/workflow/4c09fda5-61c1-4475-a029-10539080676f/job/e9af46c6-7bbf-47ea-954b-3abc71ce9dce)
used [exact commit 3644e2e](https://github.com/science-prince/ai-math-research-2026/tree/3644e2e7805a0674a79c671bf085ed435f473ae1/ci/deeper-mathlib-20261230)
and completed successfully in 2m24s. The run validated all manifest
checksums and pinned Lean v4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, with cache retrieval exit 0.
The successful adapter files and original individual stdout logs are in
[`validated-678/`](validated-678/). All 17 new audits depend only on the
standard `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.

| File | What it checks | Declarations | Actual exit / time |
|---|---|---:|---:|
| `ConcreteRoots.lean` | Real square and cube radicals; complex embedding and magnitude; the same archived Cardano/root/norm packet for q≥750³ | 6 | 0 / 8.579518526 s |
| `ConcreteTaylor.lean` | Complex exponential Taylor convergence and remainder; log-disk bound; real/complex exp-log compatibility; real Taylor majorant | 7 | 0 / 4.916181688 s |
| `ConcreteLogEndpoint.lean` | Four checked real scalar results including an exact Taylor-tail inequality, one tangent endpoint and `log 750` sample | 4 | 0 / 3.967976854 s |

Roots has four harmless preexisting-style Prop/def linter notices. The
unchanged previously verified Stdlib dependency recompiled to an .olean
in 9.633111871s, with 59 existing audits, not new declarations.
The pins/exit text in this folder is explicitly a selection from the
whole console, not a complete raw copy.

## Original failed experiment

[`diagnostics/run-674/`](diagnostics/run-674/) preserves all three exact
original inputs (as `.lean.txt` so diagnostic inputs are not confused
with passed proofs) and genuine exit-1 logs from
[run #674, job 48](https://app.circleci.com/pipelines/gh/science-prince/ai-math-research-2026/674/details?useNewPipelines=true&workflowId=05f2a47d-fbfe-416d-8c17-e37b83c91744&job=207b91e3-f11f-4e0e-9e21-079f30ddf30f&buildNumber=48&jobType=build).
[Original commit 4e229ae](https://github.com/science-prince/ai-math-research-2026/tree/4e229aea6b367c214d29fe692dc6db2c5bf16f4e/ci/deeper-mathlib-20261230)
is immutable. Its root test used a nonexistent name for norm inversion,
the Taylor test had a redundant tactic after the goal had closed, and
the log test needed exact Nat-cast alignment and removal of a redundant
tactic. Neither the exact target statements nor the dependency pins
changed in the reviewed revision.

On checkout of either pinned CI commit, the exact command is
`timeout --signal=TERM --kill-after=10s 11m bash ci/deeper-mathlib-20261230/run.sh`.
The unchanged driver fetches the pinned dependencies, verifies the
toolchain release SHA, compiles the Stdlib packet first and invokes each
adapter under `lake env` with individual status/audit logs. The original
dependency source and runner configuration are available at both commits.
