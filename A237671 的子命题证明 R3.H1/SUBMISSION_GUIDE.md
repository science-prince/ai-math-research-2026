# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a237671` (OEIS A237671)
- **成果类型**：官方 Lean 4 完整形式化证明（Proof of Reduction Step `R3.H1`）
- **目标文件相对路径**：`proofs/oeis-a237671.R3.H1.lean`
- **依赖前置归约**：`reductions/oeis-a237671.R3.lean`（本包内已附带，需先合入 `R3` 后再提交 `R3.H1` PR，或按官方批次规则依序提交）
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在 `reductions/oeis-a237671.R3.lean` 合入 `lefttosolve2/open-math-agents:main` 后，同步本地 `main` 并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a237671-R3-H1
   ```
2. 将 `proofs/oeis-a237671.R3.H1.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh proofs/oeis-a237671.R3.H1.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Proof: oeis-a237671.R3.H1`
   - **建议 PR 描述**：
     > Complete Lean 4 proof of `OMA.R_oeis_a237671_R3.H1` (Consecutive Max-Digit Exclusion for OEIS A237671): for every base $B \ge 3$ and $i \in \mathbb{N}$, at least one of $b_B(i)$ and $b_B(i+1)$ has at most one base-$B$ digit equal to $B - 1$.
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`.
