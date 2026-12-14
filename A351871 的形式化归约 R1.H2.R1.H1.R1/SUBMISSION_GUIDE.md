# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a351871` (OEIS A351871)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a351871.R1.H2.R1.H1.R1.lean`
- **依赖前置归约**：`reductions/oeis-a351871.R1.H2.R1.lean`（已合入主分支）
- **PR 冲突核验**：已核查全部 8 个开放 PR（#283487, #230222, #221758, #280187, #247941, #216707, #264644, #250060），均未占用 `reductions/oeis-a351871.R1.H2.R1.H1.R1.lean`。
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，0 warnings，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a351871-R1-H2-R1-H1-R1
   ```
2. 将 `reductions/oeis-a351871.R1.H2.R1.H1.R1.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a351871.R1.H2.R1.H1.R1.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a351871.R1.H2.R1.H1.R1`
   - **建议 PR 描述**：
     > Substantive reduction for `OMA.R_oeis_a351871_R1_H2_R1.H1` (eventual periodicity of adjacent gcds on positive mixed orbits of Gerbicz's recurrence).
     > - Introduces the smaller factor $d_n = \min(g_n, (a_n+a_{n+1})/g_n)$ and proves the exact linear-affine majorant $a_{n+k} \le \alpha_{n,k}\max(a_n,a_{n+1}) + \beta_{n,k}$.
     > - Splits `R1.H2.R1.H1` into two independent hypotheses: `H1` (boundedness of $d_n$ along every positive mixed orbit) and `H2` (uniform finite-horizon contraction $\alpha \le 1/2$ on two consecutive steps).
     > - Also proves the converse `exact_from_bounded_returns : OMA.R_oeis_a351871_R1.H2 → H1 ∧ H2`, confirming neither hypothesis is stronger than the mixed branch of Gerbicz's conjecture.
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`, 0 warnings.
