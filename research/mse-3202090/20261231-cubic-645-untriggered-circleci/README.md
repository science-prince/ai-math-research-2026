# Frozen runner, not triggered

User project scope: existing public `gh/science-prince/ai-math-research-2026`,
dedicated branch `ci/deeper-mathlib-20261230` from live head
`77c3df672a5eda5f768791ec3e98a6791def3d21`. One single fast-forward if approved separately. **This
directory in personal PR #457 is inert. No CircleCI branch push, new
job, rerun, cache save, paid use or official submission was made.**

Read-only UI check (2026-12-31, early 17:05 Beijing): current plan **Free**;
5,162 of 30,000 credits used, **24,838 remaining**. No credential or
payment flow. Previous job 726 gives ~72.09s cache acquisition and
~40.59s compiled shared source; neither is a live cached hit guarantee.

Only these byte copies belong in a hypothetical single commit:
- `config.CANDIDATE.yml` → `.circleci/config.yml`
- `freeze.json` → `ci/deeper-645-20261231/freeze.json`
- `prepare-645.py` → `ci/deeper-645-20261231/prepare-645.py`
- `run.sh` → `ci/deeper-645-20261231/run.sh`

The exact analytic candidate is immutable `bbdc9a2502766f7219f6b775fa04a1df8b7bd658`.
Its module manifest is `e1693b09f7f4fde0bfeff5d73a4231b4c94fddc2dff962521954d10228dc3f95` and modular
driver is `d06b15a305b2057687a8454e544428719aad7607429ddcc9dde6105459241fdc`. These are downloaded as public
pinned bytes. All 31 source digests are checked before the first Lean
module. Lean release tar, toolchain ABI, FC commit, Mathlib and all package
pins are checked. Existing public dependency cache is downloaded only
into the ephemeral job; no CircleCI cache or workspace is saved.

**Execution limits:** one Gen1 Large job, exactly one branch filter,
hard 9 minutes/180 free credits including operator monitoring.
Command timer 500s (+2s kill grace), per-stage timers and 390s total
Lean compilation sublimit. Watch from actual job start; cancel within
the remaining allowance before nine minutes if needed. No retry on a
hash, download, cache, compilation, audit or timeout failure. Each
module's actual log is preserved separately; compiled .oleans,
archives, authentication data and third-party contents are not archived.
This does not run an official checker or any finite q certificate.

## Explicit first checks and known risks

1. First compile the two unchanged concrete Taylor/log dependencies and
   the already accepted exact integer endpoints; then `Cubic645RealScalars`
   and `Cubic645TangentPotential`. Source review isolates the highest
   risk to casts between the exact List-based integer numerators and
   Mathlib's Finset Taylor series, the `upper14` denominator clearing,
   and the `div_pow`/negative-log normalization. These interfaces were
   not run. Do not assume the old 750 proof verifies them. Stop at the
   first nonzero exit.
2. Tangent positivity/zero-degree boundary and the finite index casts
   in the exact affine interpolation may require Mathlib elaboration
   repair. The integer 33 nodes, actual canonical row sum, and column
   coordinates themselves already have separate Init checks.
3. Later stages also need actual verification of the concrete same-minor
   centering and joint-exp interfaces. The earlier monolithic stdin
   run timed out in old dependencies and never reached them. This
   sequence uses one compiled .olean instead. The new 645 root
   inverse factor and density use new constants, not 750 premises.
4. Only the actual final named audit and EXIT0 for **every** stage can
   update the Lean analytic bound. If one stage fails, keep its raw
   diagnostic and count only preceding fully passed new modules.

Local validation here was Bash parsing and Python AST + YAML parse with
the single job/caps/branch/dependency order checked; audit parser was
also exercised against archived actual clean logs and an actual failed
`sorryAx` diagnostic. No external execution.
