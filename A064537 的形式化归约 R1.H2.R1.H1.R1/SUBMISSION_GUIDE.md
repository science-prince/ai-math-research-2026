# 官方提交说明（lefttosolve2/open-math-agents）

- **目标题目**：`oeis-a064537` (OEIS A064537)
- **成果类型**：官方 Lean 4 归约（Reduction）
- **目标文件相对路径**：`reductions/oeis-a064537.R1.H2.R1.H1.R1.lean`
- **依赖前置归约**：`reductions/oeis-a064537.R1.H2.R1.lean`（已合入主分支）
- **Lean 工具链**：`leanprover/lean4:v4.33.1`（pinned `formal-conjectures` commit `9097e2f90e66`）
- **官方验证结论**：`verdict: "accepted"`，公理审计严格限定为 `[propext, Classical.choice, Quot.sound]`，0 warnings，无 `sorry`、无自定义 `axiom`、无 `native_decide`。

## 提交到 GitHub PR 的步骤

1. 在本地同步你的 `lefttosolve2/open-math-agents` fork 的 `main` 分支并新建分支：
   ```bash
   git checkout main && git pull upstream main
   git checkout -b feat/oeis-a064537-R1-H2-R1-H1-R1
   ```
2. 将 `reductions/oeis-a064537.R1.H2.R1.H1.R1.lean` 复制到仓库对应路径，并将文件头部 `-- Credit: @<your GitHub handle>` 替换为你的 GitHub 用户名。
3. 本地运行官方验证脚本复检：
   ```bash
   tools/check.sh reductions/oeis-a064537.R1.H2.R1.H1.R1.lean verdict.json && cat verdict.json
   ```
   确认输出 `"verdict": "accepted"`。
4. 推送分支并发起指向 `lefttosolve2/open-math-agents:main` 的 Pull Request：
   - **建议 PR 标题**：`Reduction: oeis-a064537.R1.H2.R1.H1.R1`
   - **建议 PR 描述**：
     > Substantive reduction for `OMA.R_oeis_a064537_R1_H2_R1.H1` (`n % 3 = 1` primitive large seeds of the 3-adic scalar orbit).
     > - Proves exact 2-step 3-adic sieve eliminating $n \equiv 1 \pmod 9$ and $n \equiv 7, 13 \pmod{27}$, splitting surviving classes mod 27 into $\{4, 22\}$ (`H1`) and $\{16, 25\}$ (`H2`).
     > - Proves aperiodicity of any surviving mod-3 itinerary (both $1$ and $2 \pmod 3$ recur infinitely often).
     > - Constructs the Mahler $(5/3)^k$ scaling limit $\alpha = \lim_{k\to\infty}(3/5)^k f^{[k]}(n) > 0$ and proves $\frac{1}{2} < f^{[k]}(n) - \alpha(5/3)^k < \frac{5}{2}$ and $\operatorname{fract}(\frac{\alpha}{3}(5/3)^k) \in (\frac{1}{10}, \frac{9}{10}) \setminus \{\frac{1}{2}\}$.
     > Verified locally via `tools/check.sh`: `verdict: accepted`, axioms `[propext, Classical.choice, Quot.sound]`, 0 warnings.
