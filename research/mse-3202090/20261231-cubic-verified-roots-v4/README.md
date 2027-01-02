# Pin-checked v4 cubic dependency replay

Target: `mse-3202090.R1.H2.R3.H1`. This is a successful standalone Lean dependency replay from the exact bytes of the v4 aggregate. It is a research-stage update to the existing personal PR #457, not the concrete Mathlib joint-minor run, a new finite exclusion, the registered theorem, or acceptance by the Left to Solve stock checker.

The aggregate retains the four hoisted imports and restores the second already-written `CubicScalarEmbedding` namespace block, including `map_inverse` and `map_neg`. That repairs the exact missing namespace from [CircleCI #683](https://app.circleci.com/workflow/43c8e24a-017b-4841-8d5b-390588088865/job/ddf37070-4d60-4fcd-84dc-a63c6bc52c80). A read-only assembly of the pinned archives produced the exact 399,231-byte, 9,473-line aggregate before the Lean process ran.

## Reproduce

Use the [research checkout at `1e4ab3e…`](https://github.com/science-prince/ai-math-research-2026/tree/1e4ab3e79a0850527b90daeceb2facf61c34e003/research/mse-3202090) for `RESEARCH_CHECKOUT` and the [exact #678 original root file](https://github.com/science-prince/ai-math-research-2026/blob/3644e2e7805a0674a79c671bf085ed435f473ae1/ci/deeper-mathlib-20261230/CubicVerifiedRoots.lean) for `ROOTS_ORIGINAL`; these identify the public files to supply, not commands published by an external site. The script asserts its input hashes and exact output hash.

```bash
python3 compose_shared.py "$RESEARCH_CHECKOUT" "$ROOTS_ORIGINAL" > CubicVerifiedRoots.lean
test "$(lean --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
set -o pipefail
timeout --kill-after=5s 180s lean --threads=2 --stdin < CubicVerifiedRoots.lean 2>&1 | tee CubicVerifiedRoots.replay.log
python3 check_axioms.py CubicVerifiedRoots.replay.log
```

The recorded actual process used the pinned local Lean 4.33.1 executable, `timeout --kill-after=5s 180s <lean> --threads=2 --stdin`, and the aggregate on standard input. Exit **0**. Elaboration and checking took **72.211955278 seconds**. The unmodified combined stdout/stderr is [CubicVerifiedRoots-v4.actual.log](CubicVerifiedRoots-v4.actual.log): **54,103 bytes**, SHA-256 `07abe91dae92870282d6c788d73e158542f49fd4943de573389024217052559b`.

The log has **479 audit entries**, with **15 axiom-free**. The others use only subsets of `propext`, `Classical.choice`, `Quot.sound`. It has no `sorryAx` or compiler error. This is the count of audited declarations in this combined stream, not 479 newly proved stages. The frozen `ConcreteMinorSandwich` v2 source matches SHA-256 `e7393acd20681569dfcaa15102edf97530fdcc0be52cf9489feb67665cfdf891`; it is not a checked joint theorem in this record.

No CircleCI or Colab job was started and no credits were consumed for this replay.
