# 官方 PR 提交指南：`reductions/oeis-a357961.R1.H2.R1.H1.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a357961`（#5）
- **归约文件**：`reductions/oeis-a357961.R1.H2.R1.H1.R1.lean`（承接前置归约 `reductions/oeis-a357961.R1.H2.R1.lean` 的开放叶节点 `H1`）
- **前置依赖**：需先合入 `reductions/oeis-a357961.R1.H2.R1.lean`（见配套压缩包 `oeis-a357961.R1.H2.R1_verified.zip`）。
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. 无条件证明 OEIS A357961 在 $\mathbb{N}_{\ge 1}$ 上的完整**满射性/双射性**（`a_surj`）。
  2. 证明非递增步的精确组合充要刻画 `a_le_self_iff_weight_le_preholes`：$a(z) \le z \iff \operatorname{weight}(a(z-1)) \le |\{u \in [1, z] : u \notin \operatorname{terms}(z-2)\}|$，并推出前驱为 $2$ 的幂次时必满足 $a(z) \le z$（`a_le_self_of_weight_eq_one`）。
  3. 将 `R1.H2.R1.H1` 归约为二进逃逸窗口内两类不相交元素（逃逸边目标 `H1` 与非逃逸窗口元素 `H2`）的权重与前孔数交叉不等式。

## 2. 提交前本地复核步骤
1. 在 `reductions/oeis-a357961.R1.H2.R1.lean` 已合入（或同分支包含）的仓库中复制本文件：
   ```bash
   cp /path/to/reductions/oeis-a357961.R1.H2.R1.H1.R1.lean reductions/oeis-a357961.R1.H2.R1.H1.R1.lean
   ```
2. 运行官方审核脚本确认通过：
   ```bash
   tools/check.sh reductions/oeis-a357961.R1.H2.R1.H1.R1.lean
   ```
   确认输出 `"verdict": "accepted"`。

## 3. 提交 Pull Request
1. 在 `R1.H2.R1` 合入后新建分支提交本文件并推送：
   ```bash
   git add reductions/oeis-a357961.R1.H2.R1.H1.R1.lean
   git commit -m "Add verified reduction reductions/oeis-a357961.R1.H2.R1.H1.R1.lean"
   git push -u origin feat/oeis-a357961-R1-H2-R1-H1-R1
   ```
2. 向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request，附上 `REPORT.md` 与 `verdict.json`。
