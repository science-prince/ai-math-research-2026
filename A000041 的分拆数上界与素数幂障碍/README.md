# A000041 的分拆数上界与素数幂障碍

[ErdosBound.lean](ErdosBound.lean) 形式化 `p(n) < exp(π√(2n/3))`（`n ≥ 1`）及其指数约束。如果 `p(n) = y^q` 且 `y > 1`，则 `q² < 14n`。[BridgeLemmas.lean](BridgeLemmas.lean) 证明了平方余数、素因子赋值、欧拉判别法及条件归约所用的代数引理。有限区间排除、Ramanujan 同余及完整素数幂目标仍待核验或证明。

This archive contains the Lean-checked partition bound, its exponent bound and algebraic lemmas for a conditional reduction of the perfect-power question. The archived statement and reduction under `OMAStatements/` and `OMAReductions/` are upstream inputs. The compiled auxiliary theorems were individually audited for transitive axioms.

Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在该固定版 Mathlib 环境中，依次编译 `OMAStatements/S_oeis_a000041.lean`、`OMAReductions/R_oeis_a000041_R1.lean` 以及两个成果模块，将各 `.olean` 放入同层模块路径并加入 `LEAN_PATH`，再编译 `verification/*_Audit.lean`。见 [上界回执](verification/ErdosBound.json)与[代数引理回执](verification/BridgeLemmas.json)。
