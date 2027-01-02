# Exact inputs and local receipt

Lean 4.33.1; Formal Conjectures clone commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Upstream Open Math Agents commit `3cc3e12c62895b12caf682152c8ba7ed906cdcd9`.

Upstream path prefix `opg-subgroup-formed-by-elements-of-order-dividing-n` is abbreviated as ID in this table. Dependency copies are byte-for-byte, only their local Lean module paths are staged by `replay_local.sh`.

| Upstream path | Git blob | SHA-256 |
| :-- | :-- | :-- |
| statements/ID.lean | 3b2a93bd9d87504431414fd37b9c7096ff12e9b1 | 99d204eb69eaf524d073112dfd2e74dadf7850b76775f2217ee9823225b6c91d |
| reductions/ID.R3.lean | 8d0b353613e76c2253f8d311872d9bbc66bb6650 | 0dd3d1e2d13caecec0a8a9c72e8bd88872ca2a0261702e924c65f5be58509f55 |
| reductions/ID.R3.H2.R1.lean | 36522fad964ad17c08f1d2ecfaedcf28cdbfe782 | 1d318f831288a126e650f2adcfa9e9bd38b796c024ecd4d7e0f3c558335c2142 |
| proofs/ID.R3.H2.R1.H1.lean | bd900c8fb20363d0126ba2123d7ee55ce95ed0a5 | 84427bd75d4d37201fc87ba6be82771759b5877890ce0cfa472dd89d8506a75b |

| Receipt/source | SHA-256 |
| :-- | :-- |
| FrobeniusElementary.lean | 7feaa685736f49f4e0cdcf78c1ac9b6bf1404ab765fc2b6c4389522f56e21e44 |
| FrobeniusSolvableReceipt.lean | 95c080d7fe1defe2ef60ac04170a83433411957d7183c82f7f695ef45c7db339 |

Start with existing checkouts and the pinned compiled Mathlib dependency cache. Run `bash replay_local.sh /path/to/open-math-agents /path/to/FormalConjectures`. The script uses only read-only `git show` on the pinned upstream checkout and a fresh local temporary build directory. Standard lower-proof lint warnings are incidental; named final axioms are authoritative. `python3 audit_elementary.py` independently checks the concrete extensions. Recorded local dependency and final logs are in `logs/`.
