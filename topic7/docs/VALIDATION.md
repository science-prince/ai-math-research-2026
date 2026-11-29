# Validation record

Confirmed on 2026-11-29 (Asia/Shanghai).

## Definitive results

**Platform official verdict: ACCEPTED.** PR #81703, check-proof run [46252469494](https://github.com/lefttosolve2/open-math-agents/actions/runs/46252469494), tested commit `f9421025b3819410bf2bc0533118143350095cd6`. The downloaded official artifact was checked: pr.txt is 81703, problem and target match this theorem, and verdict is accepted. See [official-verdict.json](../verification/official-verdict.json), [official-pr.txt](../verification/official-pr.txt) and [acceptance.json](../verification/acceptance.json).

The official original-import/root-target check reported exactly `propext`, `Classical.choice`, and `Quot.sound`. No sorry axiom or additional assumption is used.

**Repository CI: SUCCESS.** Run [46253491724](https://github.com/science-prince/ai-math-research-2026/actions/runs/46253491724) tested publication commit `76ff3668b74ce98ab27529c07bc7051ee6701ab5`. It built NisanSensitivity on Linux and independently checked the complete explicit target and permitted axioms. See [repository-ci.json](../verification/repository-ci.json) and [log excerpt](../verification/repository-ci-excerpt.log).

At confirmation, the platform PR remains OPEN awaiting automatic merging. Acceptance does not by itself establish a completed merge or awarded site points; neither is claimed here.

## Additional evidence

- Lean 4.33.1; Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
- Platform original lint.py passed; verification/lint.json.
- Official prooflen.py: 2091 → 1901, saving 190 counted characters (9.0866%), passing both shortest-proof thresholds.
- Same-definition, same-concrete-statement Mathlib compilation passed; verification/same-statement.log.
- Packaged standalone build and explicit full-target axiom audit passed locally using the PowerShell script; verification/package-check.log.
- Separate read-only mathematical and publication reviews found no blocking issue; verification/independent-review.md and publication-review.md.
- The committed platform proof is byte-for-byte equal to the platform PR's committed proof. verification/manifest.json hashes canonical committed Git blobs; preflight.json also preserves the original Windows-checkout hash with its line-ending basis explicitly identified.

## Local FC cache boundary

The local same-pin FC dependency build was stopped after the official original-import check accepted the proof. Its 176 completed olean files were retained for other topics. No local exact-original-import verdict is claimed: the definitive check for that scope is the official platform receipt above.
