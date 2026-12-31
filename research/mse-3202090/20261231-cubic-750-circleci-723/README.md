# Actual CircleCI 750 analytic splice diagnostic

This was the single authorized Deeper run for the exact cubic leaf
`mse-3202090.R1.H2.R3.H1`; it failed and stopped at the first new Mathlib
module. It was not an official checker run, no finite q sweep was run,
and no second job was started. The previously checked analytic upper
bound remains `q < 592704000`. There are still exactly 576 initial
q-grid slots covered by complete Lean finite checks.

- [CircleCI pipeline #723, job55](https://app.circleci.com/workflow/0af19529-a4f1-46de-a06e-b86feb4787f4/job/842e5dbc-8c02-453f-8861-0d0b62f210c1): Failed, worker elapsed **2m02s**.
- [Exact executed code/manifest](https://github.com/science-prince/ai-math-research-2026/tree/4e82983e68e845f68e8b2d98f43c6e8e4a732fb0/ci/deeper-750-20261231).
- [Original artifact links](artifact-links.md). [Local status capture](logs/status.txt).
- The standard x86 Docker Large job did not persist a cache. Its selective
  Mathlib hydration downloaded and unpacked 3,370 entries in **80.016657300s**.
  The Free-plan rate is an estimate (~41 credits at 20/min), not an
  independently observed post-job bill.

| Module | Actual exit | Elapsed | Result |
|---|---:|---:|---|
| Cubic750IntegerMoments | 0 | 5.047796526s | 35 audits, 6 axiom-free, no nonstandard axiom; same frozen, already checked Init module |
| ConcreteLogEndpoint | 0 | 4.451953936s | 4 standard-only audits; same frozen, already checked Mathlib prerequisite |
| Cubic750YoungProduct | 1 | 5.504146904s | Three declarations audit standard-only within the failed run; the complete module and product discount did not pass |
| Remaining 21 Lean stages | not started | n/a | No result or inferred validation |

The standard-only audit lines in the failed YoungProduct run correspond
to `pointwise`, `weighted_second`, and `exp_endpoint`. The intentionally
reported `sorryAx` on `product_discount` is fallout from the Lean errors
in the private `halfLogPoint`, not a valid proof. Distinct defects were an
exponential rewrite on a division with its minus in the numerator, and
a broad backwards rewrite changing the radicand inside another
occurrence. The remaining square-order goal was unsolved. No new
accepted module or 750 analytic bound is counted.

The original downloadable CircleCI step transport bytes are preserved
in `logs/CircleCI-step-raw.download.log` with SHA-256
`213a2adb3f8e196414dd2f8e52b73b1740147a1bc525de9e2f4a993b6d45aa3a`. The remaining files are
the per-stage/receipt text extracted from that output, removing the
terminal transport CRLF only while retaining intentional carriage
returns in the cache progress stream. All 14 were cross-checked
against the original individual artifact views after browser newline
normalization; [the hashes](SHA256-by-file.txt) refer to the preserved
bytes, not to a rendered copy. The failed Lean log and both successful
Lean logs are identical before and after that normalization. All
observed subprocess exits and the original failed diagnostics are
preserved without changing the evidence.
