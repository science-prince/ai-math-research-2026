# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a397501` (OEIS A397501)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a397501.R1.H1.R1.H1.R1.lean`
- **依赖前置归约**：`reductions/oeis-a397501.R1.H1.R1.lean`（已合入主分支）
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，0 warnings，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a397501-R1-H1-R1-H1-R1
   ```
2. 将 `reductions/oeis-a397501.R1.H1.R1.H1.R1.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a397501.R1.H1.R1.H1.R1.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a397501.R1.H1.R1.H1.R1`
   - **建议 PR 描述**：
     > Substantive reduction for `OMA.R_oeis_a397501_R1_H1_R1.H1` (disjoint nonempty balanced `{-1, 0, 1}`-relations on odd binomial rows `2m+1`).
     > - Eliminates all small odd rows `m < 71` (`n ≤ 141`) in the Lean kernel via pivot elimination certificates.
     > - Proves minimal-support indecomposability, support size ≥ 3, span width ≥ 2, sign & parity balance, superincreasing threshold `n + 1 < 3*q`, and bilateral endpoint divisibilities `n - p ∣ q.descFactorial (q - p)` and `q ∣ (n - p).descFactorial (q - p)`.
     > - Splits remaining large rows (`m ≥ 71`) into 3 mutually exclusive geometric regimes: separated (`H1`), nested (`H2`), and crossing (`H3`) spans.
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`, 0 warnings.
