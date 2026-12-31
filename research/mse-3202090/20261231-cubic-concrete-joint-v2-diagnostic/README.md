# Frozen concrete same-minor v2: genuine local exit 1

Scope: exact registered cubic leaf `mse-3202090.R1.H2.R3.H1`; this is a diagnostic for one concrete analytic integration, not a complete solution or the upstream stock checker.

Use the exact immutable original adapters and archive explained in [the v4 aggregate evidence](../20261231-cubic-verified-roots-v4/). The earlier local cache attempt stopped because the baseline had only a partially initialized copy of the `plausible` package. A fresh isolated scratch copy deliberately omitted that incomplete checkout, fetched the original public manifest dependency `b7eb3304aeae834b12dda98993a37f6a41f6f0bb`, checked its SHA, and left the baseline unchanged. The corrected local cache check exited 0 with the exact Lean, formal-conjectures and Mathlib pins. It fetched only the closure of `Mathlib.Tactic`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Analysis.Complex.Exponential` and `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`.

The subsequent Lean calls were made with the named source files, on the pinned Lean 4.33.1 toolchain, `--threads=2`, and a separate output directory added to the `lake env` `LEAN_PATH` for the Mathlib modules. The dependency was limited to 180 seconds and each Mathlib module to 85 seconds. The first three calls produced their exact `.olean`; the v2 run did not.

| Module | Exit | Seconds | Audit result |
|---|---:|---:|---|
| `CubicVerifiedRoots` v4 | 0 | 84.385275637 | 479 standard/empty |
| `ConcreteRoots`, imported against v4 | 0 | 13.792322149 | 6 standard only |
| `ConcreteTaylor` | 0 | 6.948608797 | 7 standard only |
| `ConcreteMinorSandwich` frozen v2 | 1 | 11.059059340 | 10 printed audits, including failure-recovery `sorryAx` |

The v2 source checksum remains `e7393acd20681569dfcaa15102edf97530fdcc0be52cf9489feb67665cfdf891`. The exact raw failure (2,401 bytes) has SHA-256 `854b80c420d3de831a0a6335d946d48ca6c9332997c9d4191682437b375512b0`. Its five errors are at lines 29, 76/82, 211, 214, and 326: apply both exponential arguments; use concrete of-real homomorphism rules after the log step; use explicit Int/Nat cast injectivity for the three lambda-shaped hypotheses. The warning at line 257 is unused syntax only. A hypothetical [v3 five-line diff](ConcreteMinorSandwich-v3.CANDIDATE.diff) changes only those proof bodies. The file is explicitly unrun at this record and not a passed joint theorem.

Nothing was sent upstream. No CircleCI, GitHub Actions, or Colab job was opened for these local checks. Actual finite Lean coverage is unchanged.
