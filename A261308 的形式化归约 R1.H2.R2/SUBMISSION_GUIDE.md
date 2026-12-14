# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a261308` (OEIS A261308)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a261308.R1.H2.R2.lean`
- **依赖前置归约**：`reductions/oeis-a261308.R1.lean`（已合入主分支）
- **PR 冲突核验**：已核查开放 PR #228231（`proofs/oeis-a261308.R1.H1.lean`）与 #284469（`reductions/oeis-a261308.R1.H2.R1.lean`），均未占用 `reductions/oeis-a261308.R1.H2.R2.lean`。
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，0 warnings，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a261308-R1-H2-R2
   ```
2. 将 `reductions/oeis-a261308.R1.H2.R2.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a261308.R1.H2.R2.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a261308.R1.H2.R2`
   - **建议 PR 描述**：
     > Substantive reduction for `OMA.R_oeis_a261308_R1.H2` (`n > 3000`) via the reset-interval safety invariant.
     > - Formally proves reset lower bound ($r \ge 333$), reset safety, unit-step safety preservation, first nonunit decrement safety (`first_nonunit_safe`), and the telescoping linear bound $16P + 5D(m) \le 16a(m) + 5(9P+8)$ showing any post-jump state with $D(k+1) \ge 6P$ is unconditionally safe.
     > - Reduces `R1.H2` to two hypotheses on second-or-later nonunit decrements with deep candidate drop $D(k+1) < 6(8r+7)$: direct-zero landings (`H1`) and non-terminating jumps (`H2`).
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`, 0 warnings.
