# 官方 PR 提交指南：`reductions/oeis-a357961.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a357961`（OEIS A357961 轨道周期性猜想）
- **归约文件**：`reductions/oeis-a357961.R2.lean`（660 行，0 warning，独立根归约）
- **目标定理**：`OMA.R_oeis_a357961_R2.main : H1 → H2 → type_of% @OMA.S_oeis_a357961.main`
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学突破**：
  1. 无条件形式化证明了 OEIS A357961 序列在 $\mathbb{N}_{\ge 1}$ 上的**满射性与双射性**（`a_surj` 与 `a_inj`），以及精确上界 $a(n) \le n + \lfloor\log_2 n\rfloor$ 与割容量界 `exit_card_le_log`。
  2. 通过强归纳法与双射结构，将原命题直接归约到**严格局部极小点**（$4 \le n$，$n < a(n) \le n + \lfloor\log_2 n\rfloor$，且存在 $p > n$ 使 $a(p)=n$）的有限步回落问题，并按二进制汉明权重 `weight n` 的奇偶性拆分为两个对称子假设 `H1`（偶权重）与 `H2`（奇权重）。

## 2. 提交前本地复核步骤
1. Fork 并克隆官方仓库 `https://github.com/lefttosolve2/open-math-agents`：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a357961-R2
   ```
2. 将本压缩包中的 `reductions/oeis-a357961.R2.lean` 复制到仓库对应路径：
   ```bash
   cp /path/to/reductions/oeis-a357961.R2.lean reductions/oeis-a357961.R2.lean
   ```
3. 运行官方验证脚本确认通过：
   ```bash
   tools/check.sh reductions/oeis-a357961.R2.lean
   ```
   确认输出包含 `"verdict": "accepted"` 且无报错。

## 3. 提交 Pull Request
1. 提交代码并推送到你的 Fork：
   ```bash
   git add reductions/oeis-a357961.R2.lean
   git commit -m "Add verified root reduction reductions/oeis-a357961.R2.lean"
   git push -u origin feat/oeis-a357961-R2
   ```
2. 在 GitHub 上向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request：
   - **标题建议**：`Add verified reduction reductions/oeis-a357961.R2.lean`
   - **PR 说明**：简要附上 `REPORT.md` 中的核心证明思路（含无条件满射/双射定理 `a_surj` 与严格局部极小点归约）及 `verdict.json` 的审核结果。
   - **冲突说明**：本文件为独立根归约 `R2`，与现有 `R1` 及针对 `R1.H1` 的开放 PR（`#181801`、`#193378`）无文件路径冲突。
