# `oeis-a237671.R6` 提交指南（lefttosolve.com / open-math-agents）

## 1. 提交内容概览
本压缩包包含针对开放猜想 **OEIS A237671**（$B \ge 2$ 进制排序加斐波那契数列的最终周期性）的独立根归约（Root Reduction）及其官方验证结果：

- `oeis-a237671.R6.lean`：Lean 4 形式化根归约文件（目标路径：`reductions/oeis-a237671.R6.lean`）
- `verdict.json`：官方 `tools/check.sh` 校验通过凭证（`"verdict": "accepted"`）
- `REPORT.md`：英文研究与形式化报告

## 2. 数学核心亮点
本归约围绕 **$B$ 进制数字亏量泛函（Deficit Functional）**
$$\Delta_B(x) := (B - 1) L_B(x) - S_B(x)$$
建立了一套独立于 `R2` 和 `R3` 的精确动力学框架，在 Lean 4 中无条件证明了：

1. **全步进位-数位和守恒律**（适用于所有 $B \ge 2$ 与任意 $x, y \in \mathbb{N}$）：
   $$S_B(\text{sortDigits}_B(x+y)) + (B-1)\,C_B(x,y) = S_B(x) + S_B(y)$$
2. **全步删零-位数变换律**（适用于所有 $B \ge 2$ 与 $x+y > 0$）：
   $$L_B(\text{sortDigits}_B(x+y)) + Z_B(x+y) = \max(L_B(x), L_B(y)) + c_{\text{top}}(x,y)$$
3. **精确亏量变换律**（无减法下溢的 $\mathbb{N}$ 恒等式）：
   $$\Delta_B(\text{sortDigits}_B(x+y)) + (B-1)(\min(L_B(x), L_B(y)) + Z_B(x+y)) = \Delta_B(x) + \Delta_B(y) + (B-1)(C_B(x,y) + c_{\text{top}}(x,y))$$
4. **破纪录跃迁处的亏量超加性与上界**（$B \ge 3$）：每当 $b_B(k+2)$ 严格刷新历史位数纪录时，两亲本必等长 $L \ge 1$、全部 $L$ 列进位且和无零位，满足
   $$\Delta_B(b_B(k+2)) = \Delta_B(b_B(k)) + \Delta_B(b_B(k+1)) + (B - 1)$$
   以及 $\Delta_B(b_B(k)) + \Delta_B(b_B(k+1)) + 1 \le (B-2)L$。
5. **小进制无条件消除**：直接完成 $B = 2$ 与 $B = 3$ 的最终周期性证明，将主定理归约到 $B \ge 4$ 的两个独立亏量命题 `H1`（破纪录亲本亏量下界，可由连续最大数字排斥直接证明）与 `H2`（破纪录子项亏量一致上界）。

## 3. 提交步骤（PR 到 `lefttosolve2/open-math-agents`）
1. 将 `oeis-a237671.R6.lean` 放入仓库的 `reductions/oeis-a237671.R6.lean`（提交前确认远端 `main` 分支尚无同名编号；如有冲突可顺延编号并同步修改 `namespace OMA.R_oeis_a237671_R<n>`）。
2. 在仓库根目录复验：
   ```bash
   tools/check.sh reductions/oeis-a237671.R6.lean
   ```
   确认输出 `"verdict": "accepted"`，且仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无 `native_decide`、无告警。
3. 新建分支并提交 PR，标题建议：`Add reduction R6 for oeis-a237671 (deficit functional & carry/zero-deletion dynamics)`。
