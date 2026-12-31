# 645 discrete tangent and hard-coded numeric bridge in Init

This binds all 33 actual row-table nodes to the exact piecewise-linear
row budget in the [645 proof](../20261231-cubic-645-quantile/Quantile645.md).
These are real stdin-only Lean 4.33.1 kernel runs; no Mathlib or cloud.
The inputs and diagnostic logs are kept byte-for-byte.

| Module | Exit and real wall time | Added audit lines |
|---|---|---:|
| Cubic645DiscreteRowGeneric | 0 / 2.318111051s | 4 |
| Cubic645TangentTable | 0 / 4.500405354s | 11 (interpolation and table) |
| Cubic645TangentNumerics | 0 / 5.524264660s | 4 (integer certificates) |

The final all-in-one input SHA-256 is
`f3c33448967e72089079042145aab1b64feb747da0afb1716d6cb05e52ad16c1`. Its 19 audit lines have only
standard axioms; the factorial-clearing certificate is axiom-free.
Earlier audited prerequisites in the longer replays are not
additional new audits.

On the integer-scaled interpolation grid, the exact middle-of-step
sum is the trapezoid budget for each affine segment, and monotonicity
charges only the endpoint difference when comparing a left row sum
to that refined sum. The 33 real table numerators are installed, each
row is proved monotone and the sum has trapezoid numerator 36149168
and endpoint range sum 3654688. The universal result for `K>9851`
is `rowTotal(0,K)+rowTotal(1,K)+rowTotal(2,K)<3615660*K^2`.
Dividing by `6*K^2*10^6` at the later real splice gives the row
budget <0.602610. The published 645 scalar margin accommodates that
rounding.

Independently of the table summation, the same 33 nodes now have
axiom-audited closed integer certificates for the needed logarithm
inputs. With `z=a/(8*10^9)`, `C=(8*10^9)^14*14!*14` and the
literal Taylor common numerator `N`, the checker proves
`vNum*N^8 < 1000*C^8` at every node. It also verifies the
cleared tangent rational inequality using the same table entries.
The transfer from this exact numerator to the old Mathlib lemma
`exp_split_upper14`, the real log/tangent statement, the actual
complex joint Taylor estimate, the 645 root/geometry and the final
norm sandwich remain separate unchecked tasks. No new q scan, 645
Lean analytic theorem or official proof is claimed.
