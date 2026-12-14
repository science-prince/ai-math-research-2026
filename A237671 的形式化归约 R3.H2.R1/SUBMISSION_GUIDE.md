# 官方 PR 提交指南：`reductions/oeis-a237671.R3.H2.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a237671`（#7）
- **归约文件**：`reductions/oeis-a237671.R3.H2.R1.lean`（承接 `reductions/oeis-a237671.R3.lean` 的唯一剩余叶节点 `R3.H2`）
- **前置依赖**：需先合入 `reductions/oeis-a237671.R3.lean`（见配套压缩包 `oeis-a237671.R3_verified.zip`；其兄弟叶节点 `R3.H1` 已有完整证明 `oeis-a237671.R3.H1_proof_verified.zip`）。
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **14 个小进制内核完全消除（$3 \le B \le 16$）**：通过线性时间尾递归对迭代器在 Lean 4 内核直接认证三进制至十六进制（含十进制 $B=10$ 与十六进制 $B=16$）的精确周期性，无条件证明 $3 \le B \le 16$ 的 `R3.H2`。
  2. **记录跃迁全列进位守恒与父项亏损重构**：证明 $S(z) + (B-1)L = S(x) + S(y)$，彻底消去后继项 $z$，将 `R3.H2` 归约为 $B \ge 17$ 奇/偶进制的父项数位和亏损界。

## 2. 提交前本地复核与 PR 步骤
1. 在包含 `reductions/oeis-a237671.R3.lean` 的仓库分支中复制本文件并运行：
   ```bash
   cp /path/to/reductions/oeis-a237671.R3.H2.R1.lean reductions/oeis-a237671.R3.H2.R1.lean
   tools/check.sh reductions/oeis-a237671.R3.H2.R1.lean
   ```
2. 确认 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
