# Stage A passed, CircleCI #750 job 59

The approved single Stage A job actually **succeeded**: 2m26s overall, main step 2m21s, ephemeral Mathlib cache 76.747661372s, and module driver 45.303704062s EXIT0. It really used the recorded four frozen source byte hashes and all 12 exact module sources. The Lean loop stopped after this approved stage, accepted all 12 modules with a fresh .olean and no additional axioms, and produced 73 named audits. All 12 original per-module audit texts, source/toolchain receipts, and the unedited module verdict ledger are stored under `actual/`; only original displayed text is transcribed, with matching recorded fingerprints. The aggregate console and cache progress logs are not used as extra proof evidence.

| New accepted Mathlib stage | Actual Lean runtime | Named standard-only audits |
| --- | ---:| ---:|
| TangentPotential V4, all row-index potential and zero branches | 4.073571 s | 3 |
| ErrorScale V2, strict uniform exponential tail | 5.777846 s | 4 |
| Geometry, actual parameter / rank-shape packet | 5.927620 s | 1 |

The other nine are dependency replays (including already accepted RealScalars V2). Do not count them again. The three sources copied to `validated/` are exact accepted input bytes. The only audited axioms are `propext, Classical.choice, Quot.sound` or no axioms. Any warnings are retained. The approved freeze was `13a9811fc9a6897e7d65f8e8e57408a26c4bead1`; trigger once only to `33fd5c911a9cef98963173a50fdb76630fda6556`. Free organization plan showed 5,250 used before and 5,299 after of 30,000 (24,701 free, displayed change +49). This is an account-wide usage observation, not a separate billing claim.

Scope did not expand past A: no B–D, no shared aggregate, no current full analytic 645 upper bound, no finite range or official stock check, no official action, no persistent cache. The previously completed Lean cutoff is still q < 840³ and finite coverage remains 576 grid slots. Best paper cutoff is still q < 645³. No further run was started.

[Original CircleCI job](https://app.circleci.com/pipelines/github/science-prince/ai-math-research-2026/750/workflows/ee9d03bf-f2d0-4398-8b2c-322c74794829/jobs/59).
