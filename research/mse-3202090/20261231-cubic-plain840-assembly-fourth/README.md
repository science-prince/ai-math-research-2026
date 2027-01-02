# 840 cutoff assembly: actual root scales, exact diagnostic seams

Exact target: `mse-3202090.R1.H2.R3.H1`. Research stage on personal
PR #457, not official stock acceptance and not a new finite interval.

`CubicPlain840RootScales.lean` is the only newly accepted whole module
from this run. Actual EXIT0, 10.068702993 seconds, two standard-only
axiom audits. When q >= 840^3, its supplied actual cubic root packet
has t >= 840, log(t)>331/50 and log(q)=3 log(t). For each of that
packet's three roots, the other theorem proves the ell and lambda
norm bounds from q's actual equation, sign, p>q and m>=14, rather than
taking upper-log inequalities as hypotheses. The root packet itself
is from the earlier concrete-root and same-minor theorems.

The following attempted whole modules each exited 1. The exact
bytes and raw output are preserved, with no claim of a passed proof:

| Module | Wall (s) | Failure |
|---|---:|---|
| Weights | 9.323377459 | Natural cast of the literal 6 in the normalized list sum |
| Gamma | 9.975845081 | An explicit argument was supplied to implicit-argument `inv_neg` |
| SameMinorGlue | 9.136411761 | Scalar nonnegativity metavariable in the exponential estimate |

Weights' degree pushforward and Glue's scale formula, argument debt,
and error scale have standard-only individual audits in the failed
logs. These are not new successful whole modules, and the failing
declarations' `sorryAx` entries are elaboration recovery, not proofs.
The original exact end-to-end draft was **skipped, not run**, because
those dependencies did not pass. The three proof-body changes and two
namespace openings in the never-run assembly have been frozen as
distinct unrun drafts; theorem statements and parameters do not change.

The exact dependency pins were Lean 4.33.1
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FC
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and manifest Plausible
`b7eb3304aeae834b12dda98993a37f6a41f6f0bb`.
The development run used a separate throwaway local dependency copy
and already-recorded immutable sources. No CircleCI or Colab jobs or
credits were used. Only the following relative per-file command was
run there, in a Lake environment containing all imports and
`LEAN_PATH=.` on top of the pinned Mathlib path:

```sh
timeout --signal=TERM --kill-after=5s 60s lean --threads=2 -o CubicPlain840RootScales.olean CubicPlain840RootScales.lean
```

The 512-slot complete Lean finite coverage is unchanged. The older
first-billion dual exact computation still covers the *paper* 840
cutoff, but neither is an integrated stock proof.
