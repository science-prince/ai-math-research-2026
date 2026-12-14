# 官方 PR 提交指南：`reductions/oeis-a261308.R2.H1.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a261308`（#10）
- **归约文件**：`reductions/oeis-a261308.R2.H1.R1.lean`（承接独立根归约 `reductions/oeis-a261308.R2.lean` 的开放叶节点 `H1`）
- **前置依赖**：需先合入 `reductions/oeis-a261308.R2.lean`（见配套压缩包 `oeis-a261308.R2_verified.zip`）。
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **百万级重置区间认证（$188 \to 1{,}210{,}544$）**：在 Lean 内核形式化推进四个巨型重置区间（含 $1081511 = 673 \cdot 1607$ 的 373 步半素数段与 $9684359$ 素数段），将下界从 $r \ge 188$ 跃升至 $r \ge 1{,}210{,}544$。
  2. **直接落零精确算术与指数跳跃次数障碍**：证明 $a(k) \mid 8k+7$、$a(k)$ 为 $\ge 3$ 的奇数、$\gcd(a(k), 8(k+1)+7) = 1$，并由指数级跳跃增长界无条件推出非单位跳跃次数 $J \ge 7$。
  3. **小/大末跳拆分**：按 $a(k) \le \sqrt{8(k+a(k))+7}$ 与否拆分为 `H1` 与 `H2`。

## 2. 提交前本地复核与 PR 步骤
1. 在包含 `reductions/oeis-a261308.R2.lean` 的仓库分支中复制本文件并运行：
   ```bash
   cp /path/to/reductions/oeis-a261308.R2.H1.R1.lean reductions/oeis-a261308.R2.H1.R1.lean
   tools/check.sh reductions/oeis-a261308.R2.H1.R1.lean
   ```
2. 确认 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
