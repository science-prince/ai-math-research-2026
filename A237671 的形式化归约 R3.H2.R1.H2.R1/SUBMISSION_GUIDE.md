# OEIS A237671 (`R3.H2.R1.H2.R1`) 提交指南

## 1. 提交文件信息
- **目标问题**：`oeis-a237671`（`OMA.R_oeis_a237671_R3_H2_R1.H2`，偶数进制 $B \ge 18$ 的父项数位和亏格界）
- **提交类型**：深度归约（Reduction）
- **仓库目标路径**：`reductions/oeis-a237671.R3.H2.R1.H2.R1.lean`
- **前置依赖**：`reductions/oeis-a237671.R3.H2.R1.lean`（模块 `OMAReductions.R_oeis_a237671_R3_H2_R1`）
- **主定理**：`OMA.R_oeis_a237671_R3_H2_R1_H2_R1.main : H1 → H2 → OMA.R_oeis_a237671_R3_H2_R1.H2`

## 2. 核心数学进展
1. **内核级精确消除全部 8 个偶数进制（$18 \le B \le 32$）**：
   通过分块检查点轨道验证器 `checkCycleChain`（无需提高 `maxRecDepth`，在 Lean 4 内核中经 `decide +kernel` 严格验证），无条件证明 $B \in \{18, 20, 22, 24, 26, 28, 30, 32\}$ 均进入周期轨道（周期分别为 `180, 180, 224, 1728, 3800, 576, 4102, 3540`），将偶数进制前沿推进至 $B \ge 34$。
2. **精确 Fibonacci 模 $B-1$ 不变量**：
   无条件证明对所有 $B \ge 2$ 及 $k \in \mathbb{N}$：
   `b B k % (B - 1) = Nat.fib k % (B - 1)` 且 `(Nat.digits B (b B k)).sum % (B - 1) = Nat.fib k % (B - 1)`。
3. **偶数进制中点二分性与全列进位下界**：
   在任意破纪录位数跃迁处，无条件证明：
   - 每一数位列 $i < L$ 均满足 `d_i + e_i ≥ B`（排除进位输入为 1 时产生数字 `0` 的禁止数位对 `d_i + e_i + 1 = B`）；
   - 至少一个父项的最高位 $\ge B/2$，从而其全部数位 $\ge B/2$ 且数位和 $\ge (B/2) \cdot L$。
4. **按 $B \bmod 4$ 拆分剩余偶数进制（$B \ge 34$）**：
   将剩余问题拆分为 `H1`（$B \equiv 2 \pmod 4$，奇数中点 $B/2$）与 `H2`（$B \equiv 0 \pmod 4$，偶数中点 $B/2$），并将上述全部新证结构不变量注入两项假设的前提中。

## 3. 验证状态
- 官方校验脚本 `tools/check.sh` 结果：`"verdict": "accepted"`
- 依赖公理：仅 `[propext, Classical.choice, Quot.sound]`
- 无 `sorry`，无自定义 `axiom`，无 `native_decide`，零警告。

## 4. 提交步骤
1. 确认前置归约 `reductions/oeis-a237671.R3.H2.R1.lean` 已合入 `lefttosolve2/open-math-agents` 主分支。
2. 将压缩包中的 `oeis-a237671.R3.H2.R1.H2.R1.lean` 复制至仓库 `reductions/oeis-a237671.R3.H2.R1.H2.R1.lean`。
3. 本地复核：
   ```bash
   ./tools/check.sh reductions/oeis-a237671.R3.H2.R1.H2.R1.lean verdict.json
   ```
4. 发起 Pull Request 至 `lefttosolve2/open-math-agents`，标题建议：`Add reduction oeis-a237671.R3.H2.R1.H2.R1 (even bases 18..32 + Fibonacci mod invariant + midpoint bounds)`。
