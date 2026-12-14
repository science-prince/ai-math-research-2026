# 官方 PR 提交指南：`reductions/oeis-a351871.R1.H1.R1.H2.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a351871`（#9，奇分支无奇周期叶节点）
- **归约文件**：`reductions/oeis-a351871.R1.H1.R1.H2.R2.lean`（726 行，0 warning，基于官方已合入的 `reductions/oeis-a351871.R1.H1.R1.lean` 开放叶节点 `H2`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学突破**：
  1. **奇周期下界（`odd_cycle_term_ge_thirteen`）**：利用前驱二次不等式 $d^2 - d m + 2 m \le 0$ 证明所有正奇周期的每一项均满足 $\ge 13$。
  2. **峰值旋转规范化（`odd_cycle_peak_rotation`）**：任意正奇周期可旋转至互素奇峰态 $(a', b')$，满足 $a', b' \ge 13$、$p \ge 3$、全局峰值 $1+a'+b'$ 且 $\gcd(b', 1+a'+b') \ge 3$。
  3. **周期峰值全局上界（`cycle_peak_bound`）**：通过贪心活跃集闭包、Dirichlet 抽屉原理、向下取整差分的次调和性与离散极大值原理，对**任意**正周期（奇或混合）证明显式上界 $\mathrm{term}(a,b,k) \le 256^{3\cdot 2^p}$，从而使任意固定周期的搜索空间有限且可判定。
  4. **无损等价拆分（`main` 与 `exact_split`）**：无损拆分为有限有界高度小周期（$3 \le p \le 13$，`H1`）与大周期峰值对齐（$p \ge 14$，`H2`）。

## 2. 提交前本地复核步骤
1. 克隆你的 Fork 仓库并新建分支：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a351871-R1-H1-R1-H2-R2
   ```
2. 复制本归约文件并运行官方审核脚本：
   ```bash
   cp /path/to/reductions/oeis-a351871.R1.H1.R1.H2.R2.lean reductions/oeis-a351871.R1.H1.R1.H2.R2.lean
   tools/check.sh reductions/oeis-a351871.R1.H1.R1.H2.R2.lean
   ```
   确认输出 `"verdict": "accepted"`。

## 3. 提交 Pull Request
1. 提交并推送分支：
   ```bash
   git add reductions/oeis-a351871.R1.H1.R1.H2.R2.lean
   git commit -m "Add verified reduction reductions/oeis-a351871.R1.H1.R1.H2.R2.lean"
   git push -u origin feat/oeis-a351871-R1-H1-R1-H2-R2
   ```
2. 向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request，附上 `REPORT.md` 摘要与 `verdict.json`。
   - **冲突说明**：开放 PR `#247941` 占用的是 `.R1` 路径，本文件使用 `.R2` 路径，无文件路径冲突。
