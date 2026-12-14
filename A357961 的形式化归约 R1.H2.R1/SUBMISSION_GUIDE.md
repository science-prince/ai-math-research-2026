# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a357961` (OEIS A357961)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a357961.R1.H2.R1.lean`
- **依赖前置归约**：`reductions/oeis-a357961.R1.lean`（已合入主分支）
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，0 warnings，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a357961-R1-H2-R1
   ```
2. 将 `reductions/oeis-a357961.R1.H2.R1.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a357961.R1.H2.R1.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a357961.R1.H2.R1`
   - **建议 PR 描述**：
     > Substantive structural reduction for `OMA.R_oeis_a357961_R1.H2` (`n > 100`).
     > - Formally proves positivity and injectivity of `a` and all iterates `a^[k]` on `n ≥ 1`.
     > - Proves the sharp upper displacement bound `a(n) ≤ n + floor(log₂ n)` (`a_le_add_log`) via `2^weight(m) ≤ m + 1`.
     > - Proves `window_return_implies_cycle` (induced return map on `[1, B]` + pigeonhole + injectivity).
     > - Splits `R1.H2` into two strictly weaker, independent hypotheses: `H1` (no forever strictly increasing orbit starting in the $m$-element dyadic escape window `(2^m, 2^m + m]` for `m ≥ 7`) and `H2` (bounded forward orbits for strict descent vertices `a(z) < z`).
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`, 0 warnings.
