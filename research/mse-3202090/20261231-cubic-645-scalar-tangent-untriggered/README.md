# 645 scalar/tangent mini replay — not triggered

This is a personal-branch **UNRUN** research-stage package. It is not a workflow trigger, a cutoff proof, a new finite certificate, or an official submission.

Only new claim-bearing targets, in order:

1. `Cubic645RealScalars.V2.UNRUN.lean.txt` (staged as `Cubic645RealScalars.lean`), 14 named audits, including `Cubic645RealScalars.log_node_upper`.
2. `Cubic645TangentPotential.V3.UNRUN.lean.txt` (staged as `Cubic645TangentPotential.lean`), 3 named audits, including `Cubic645TangentPotential.potential_at_index`.

The six other modules are unchanged dependencies. Ordered actual path (stop on first error):
`ConcreteTaylor → ConcreteLogEndpoint → Cubic645EndpointNumerics → Cubic645SymbolicTaylor → Cubic645RealScalars → Cubic645SymbolicTangent → Cubic645Barycentric → Cubic645TangentPotential`.
The 8 immutable sources, exact imports, SHA-256, 61 full theorem names, and pins are in `freeze.json`. All 8 source bytes and import/audit lists are checked before any candidate Lean elaboration; successful stages require real Lean exit 0, an output .olean, exact positive audit lines, and only propext/Classical.choice/Quot.sound (or no axioms). The archived raw V1 failure and seven existing audit logs were static parser fixtures, not new compilation results. Right now both named Mathlib targets are UNRUN.

Only after separate root approval: same existing public Free project, branch `ci/deeper-mathlib-20261230`, exact sole parent `1823e8d457ec5830fd2406c64a8ad33c7005caa3`, equivalent four archived source bytes at `.circleci/config.yml` and `ci/deeper-645-scalar-tangent-20261231/{freeze.json,prepare.py,run.sh}`. A single lease-checked fast-forward only; never a manual second run. The archive branch cannot match this workflow's branch filter. No new logs from this frozen archive by itself; no private access, paid services, persistent cache, shared aggregate, other downstream modules, q sweep, official checker, or submission.

Resource estimate: one Gen1 `large` at 20 credits/min; local inner command timeout 205 s + 2 s kill grace, measured job wall cap 240 s / planned maximum 80 credits with manual cancellation if remaining margin is threatened. Expected cold replay about 125–170 s (~42–57 credits as estimate, not receipt); prior #738 dependency-cache time 77.626618426 s. Cache fetch remains ephemeral and import-scoped to four actual Mathlib roots; no claim of a warm cache. Stages/Lean all stop at first failure. Only verdict text artifacts are stored, not .oleans or cache. Check current Free balance immediately before any action; last read: 5,205 used / 30,000, 24,795 free.

Residual test risks: specialization of the already-checked ordered-field lemmas to Mathlib `ℝ` (Grind instances/definitional coercions), the concrete `List.range` → `Finset.range` sum bridge, explicit casts under `Real.exp` and normalization of `tangentShift`/barycentric products. No theorem statement or constant was edited in this plan; the goal of the targeted test is to resolve those concrete elaboration risks. Passing either is a module result only. It does not change the actual 840³ cutoff or the 576-slot finite coverage.
