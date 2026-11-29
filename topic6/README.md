# topic6：K₄ 的 Cvetković 值

**答案为 1。上游官方 Lean 检查已判定 accepted。**

本题来自 Left to Solve 的 easiest 热身列表，难度 6/100，精确 ID 为
`WrittenOnTheWallII.Test.K4_cvetkovic`。本贡献是已有结果的更短证明。
原始提交文件按官方算法计数，从 769 降为 576 字符，减少 193 字符（25.10%）。

四顶点完全图 K₄ 的邻接矩阵是对角元为 0、非对角元为 1 的 4×4 矩阵。
其特征多项式为

\[
\det(\lambda I-A)=(\lambda-3)(\lambda+1)^3.
\]

零特征值重数为 0，正特征值总重数为 1，负特征值总重数为 3。
按定义，Cvetković 值为 `n₀ + min(n₊, n₋)`，所以结果是 `0 + min(1, 3) = 1`。
Lean 证明直接展开行列式，用 `ring` 验证多项式恒等式，再按多项式根的重数计数。

此目录包含两份用途明确的 Lean 文件：

- [K4Cvetkovic.lean](K4Cvetkovic.lean)：可独立编译的 Mathlib 工程；Cvetković 定义逐字采用固定版本的上游源码。
- [submission/WrittenOnTheWallII.Test.K4_cvetkovic.lean](submission/WrittenOnTheWallII.Test.K4_cvetkovic.lean)：与上游 PR 完全相同的原始提交，保留原 import 和 `type_of%` 精确目标。

复现独立工程：安装 elan 后，在本目录运行

```bash
lake exe cache get
lake build K4Cvetkovic
lake env lean verification/AxiomAudit.lean
```

`lean-toolchain` 固定 Lean 4.33.1，`lake-manifest.json` 固定 Mathlib 为
`0df444a360eaa60ab8c11dca51a86af692955474`。本工程不需要安装 Formal Conjectures 全库。
原始提交针对的 Formal Conjectures 固定为
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。

上游 PR：[lefttosolve2/open-math-agents #79962](https://github.com/lefttosolve2/open-math-agents/pull/79962)。
官方检查：[run 46250023813](https://github.com/lefttosolve2/open-math-agents/actions/runs/46250023813)。
下载的 [official-verdict.json](verification/official-verdict.json) 确认精确原 import、根命名空间目标及公理检查通过。
最终公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
验收和合并状态记录在 [status.json](verification/status.json)。

The complete graph K₄ has characteristic polynomial `(X - 3) * (X + 1)^3`.
Its zero, positive, and negative root multiplicities are 0, 1, and 3, so its
Cvetković value is 1. This is a shorter proof of an existing warmup result,
accepted by the official Lean checker. The standalone module reproduces the
same definition and computation with pinned Mathlib; the original exact-target
submission is preserved separately.

The code is distributed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for upstream attribution.
