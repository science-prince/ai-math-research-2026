# Progress: Original #87, OEIS A292217

Status: **verified arithmetic core and paper-stage result; original problem remains open in this packet. No upstream PR was created.**

- Registered target and relevant PRs checked. This is not a replacement for the official statement or a submission asserting resolution.
- Derived exact odd/even residue compatibility and the two-defect versus sole-defect allocation. Only an odd cycle can have a sole defect; its distinguished vertex satisfies the unit quotient condition.
- Derived fixed small valuation asymptotics, explicit 2/5 dependence constants, and a mod-10 bad-count upper bound with all vertices bounded by X. A restricted-length minimum-cutoff consequence follows from the Erdős–Pollack large-step bound.
- Derived/tested the Borho four-cycle sum identity and exact mod-5 residue table, including the nonunit-base cases and an explicit published bad control.
- Strict Lean 4.33.1 core: 32 axiom audits, only standard axioms where any. Independent exact Python replay: 163,464 complete finite residue inputs and profiles, 8,500,000 divisor-graph entries in each sieve, 100,000 valuation comparisons, a dual finite-field table, and published controls. See PROOF.md, VERIFICATION.md and the logs.

Unexpected details: The known Borho #66 is a real mod-10 failure, and it lies in a one-zero base row, not the both-unit row. The first cycle sum has a harmless digit transposition in #229819: 71056, not 71506. The ambient probabilities at fixed low v2 do not behave independently of v5.
