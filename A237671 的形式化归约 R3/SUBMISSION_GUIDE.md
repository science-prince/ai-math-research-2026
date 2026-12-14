# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a237671` (OEIS A237671)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a237671.R3.lean`
- **依赖前置陈述**：`statements/oeis-a237671.lean`（已合入主分支）
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a237671-R3
   ```
2. 将 `reductions/oeis-a237671.R3.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a237671.R3.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a237671.R3`
   - **建议 PR 描述**：
     > Substantive reduction for `OMA.S_oeis_a237671.main` via the One-Sided Digit-Sum Drop Criterion.
     > - Splits eventual periodicity for all bases $n \ge 2$ into two independent hypotheses for $B \ge 3$:
     >   - `H1`: Consecutive max-digit exclusion (at least one of $b_B(i), b_B(i+1)$ has $\le 1$ digit equal to $B - 1$).
     >   - `H2`: One-sided digit-sum drop bound at strict record-length steps.
     > - Formally proves carry-sum exactness (`add_carry_sum_aux`), digit-sum upper bound (`digits_sum_le_of_lt_pow`), $B = 2$ base case, and boundedness $\Rightarrow$ eventual periodicity (`periodic_of_bounded`).
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`.
