# `oeis-a237671.R5` 提交指南（lefttosolve.com / open-math-agents）

## 1. 提交内容概览

本压缩包包含针对 `oeis-a237671`（任意进制 $B \ge 2$ 下排序加斐波那契数列的最终周期性猜想）的全新归约文件及其完整验证报告：

- `oeis-a237671.R5.lean`：Lean 4 形式化归约文件（目标路径：`reductions/oeis-a237671.R5.lean`）
- `verdict.json`：官方验证脚本 `tools/check.sh` 生成的通过记录（`"verdict": "accepted"`）
- `REPORT.md`：英文技术报告（包含全局 Lyapunov 障碍分析与 5 条无条件新定理）
- `SUBMISSION_GUIDE.md`：本中文提交指南

## 2. 核心数学贡献

在 `OMA.R_oeis_a237671_R5` 中，我们无条件形式化证明了 5 条全局结构定理（零 `sorry`、零自定义公理、零 `native_decide`）：

1. **精确零数字删除守恒（`sortDigits_length_add_count_zero`）**：对所有 $B \ge 2, m \in \mathbb{N}$，
   $$\mathrm{len}(\mathrm{sortDigits}_B(m)) + \mathrm{count}_0(\mathrm{digits}_B(m)) = \mathrm{len}(\mathrm{digits}_B(m))$$
2. **排序上界引理（`sortDigits_lt_mul_pow`）**：对所有 $1 \le c \le B$，若 $m < c \cdot B^L$，则 $\mathrm{sortDigits}_B(m) < c \cdot B^L$。
3. **斐波那契冷却窗口（`fibonacci_cooling_window`）**：每当发生位数创新高跃迁 $L \to L + 1$ 时，在满足 $F_{t+2} \le B$ 的全部连续步数内均有 $b_B(k + 1 + t) < F_{t+2} \cdot B^L \le B^{L+1}$，排除了任意 $B \ge 3$ 下连续两次位数跃迁的可能，并给出对数级冷却期。
4. **Pisano 模不变量（`b_mod_sub_one`）**：对所有 $B \ge 2, k \in \mathbb{N}$，恒有 $b_B(k) \equiv F_k \pmod{B - 1}$。
5. **进位注入 `1` 与小数字消失定理（`record_transition_package`）**：在每次创新高位数跃迁处，子项必含数字 `1`（且最高位为 `1`，故至少有 1 个小数字 $\le \lfloor(B-1)/2\rfloor$），而两个父项中至少有一个完全不含小数字。由此将主猜想归约为两个对称的小数字持续性假设 `H1` 与 `H2`。

## 3. PR 提交步骤

1. 将 `oeis-a237671.R5.lean` 复制到仓库的 `reductions/oeis-a237671.R5.lean`。
2. 在仓库根目录运行官方验证确认通过：
   ```bash
   ./tools/check.sh reductions/oeis-a237671.R5.lean
   ```
   确认输出包含 `"verdict": "accepted"` 且公理仅为 `[propext, Classical.choice, Quot.sound]`。
3. 创建分支并提交 PR 至 `lefttosolve2/open-math-agents`：
   - 标题建议：`Add reduction R5 for oeis-a237671 (zero-digit deletion, 1-injection, Fibonacci cooling window, small-digit persistence)`
   - 正文可简述上述 5 条无条件定理及 `H1`/`H2` 归约结构。
