# CircleCI #674, job 48: isolated concrete adapter experiment

Exact run commit 4e229aea6b367c214d29fe692dc6db2c5bf16f4e, tree c99de004286c986e68a810f341c35f7d5ceba09f.
The frozen original CI config is in the same commit, `.circleci/config.yml`.
The exact original 64,916-character `CubicVerifiedRoots.lean` (64 916 Unicode characters, not byte count) is kept immutably under that commit:
https://raw.githubusercontent.com/science-prince/ai-math-research-2026/4e229aea6b367c214d29fe692dc6db2c5bf16f4e/ci/deeper-mathlib-20261230/CubicVerifiedRoots.lean
SHA-256 142914e92ba5489f8b13722c1d5c26579b8ed862adc16c2fbcf5ac9f5b2150d6.
Run link https://app.circleci.com/pipelines/gh/science-prince/ai-math-research-2026/674/details?useNewPipelines=true&workflowId=05f2a47d-fbfe-416d-8c17-e37b83c91744&job=207b91e3-f11f-4e0e-9e21-079f30ddf30f&buildNumber=48&jobType=build
Exact command: `timeout --signal=TERM --kill-after=10s 11m bash ci/deeper-mathlib-20261230/run.sh`.
It ran one isolated workflow, cache retrieval exited 0. The previous Stdlib core compiled to an .olean with exit 0 in 11.100320648 seconds, with 59 standard-axiom or no-axiom audits and four prior unused section variable warnings.
All three Mathlib adapter files had actual exit 1. The exact artifact logs were read in the browser from their separate created files. No Mathlib module or official proof is declared passed.
Original branch and original raw artifacts are not modified. The candidates are private, untested delta replacements:
* Roots: only replace nonexistent Complex.norm_inv with norm_inv (general normed-division-ring lemma).
* Taylor: only remove the redundant ring call after field_simp, which already closes the displayed polynomial identity. Six unaffected audit entries had only standard axioms.
* Real endpoint: make `upper14` use the actual Mathlib cast shape for the numerator and denominator. Remove the final `exact` because `gcongr` already closed the goal. The other numeric terms, bounds and scope are unchanged.
