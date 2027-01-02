# Verified polynomial weight and real unit threshold; one associativity seam

Research stage for exact leaf `mse-3202090.R1.H2.R3.H1`, same personal
PR #457. This is not a full analytic theorem or stock checker acceptance.

- `CubicPlain840Weights.lean`: actual EXIT0 in 9.045892491s with two
  standard-only audits. The complete actual canonical row ordering
  gives the degree pushforward and, for a positive uniform half-width
  within the proven exponential width cap, the normalized log V budget
  <4.77. This consumes the already defined literal selected-column
  polynomial upper envelope and previously checked factorial correction.
- `CubicPlain840Gamma.lean`: actual EXIT0 in 13.917605414s, one standard-only
  audit. The actual log embedding and integral unit feed the exact norm
  threshold, proving m>13300 under the original cubic equation, p>q,
  permitted sign and divisibility, even m>=14, and the actual t>=750
  cubic root packet. It does not assert existence of any solution.

The remaining same-minor glue candidate still exited 1 in 8.919787186s.
Where the previous check left a scalar metavariable, the explicit
129/10 scalar now exposes the sole type mismatch: the produced bound is
`rho*(E*sum)`, while the declared `A` is `(rho*E)*sum`. Exact input
and raw failure are retained. Three other audit lines in that failed
module use only standard axioms; the failing upper argument's sorryAx
is error recovery, not a pass. The unrun one-location repair normalizes
A and multiplication associativity in the same proof line. No
assumption, constant, theorem statement or minor choice changes.

The revised end-to-end source was skipped in this run because Glue
failed; it is preserved separately and is not a Lean pass.
Previously verified dependencies were rebuilt on the same pinned
environment, not counted as new results. Actual command per attempted
adapter, with its pinned Lake dependencies already on the module path:

```sh
timeout --signal=TERM --kill-after=5s 55s lean --threads=2 -o CubicPlain840Weights.olean CubicPlain840Weights.lean
timeout --signal=TERM --kill-after=5s 55s lean --threads=2 -o CubicPlain840Gamma.olean CubicPlain840Gamma.lean
timeout --signal=TERM --kill-after=5s 60s lean --threads=2 -o CubicPlain840SameMinorGlue.olean CubicPlain840SameMinorGlue.lean
```

Pinned Lean `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FC
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and manifest public Plausible
`b7eb3304aeae834b12dda98993a37f6a41f6f0bb` all verified in a temporary
local scope. No CircleCI/Colab credits or official PR. Complete finite
Lean coverage remains the earlier 512 q-grid slots. The existing first-billion
independent dual arithmetic replay is distinct from a kernel finite proof.
