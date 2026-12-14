# 官方 PR 提交指南：`reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a397501`（#4）
- **归约文件**：`reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean`（基于官方已合入的 `reductions/oeis-a397501.R1.H2.R1.H2.R1.lean` 开放叶节点 `H1`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **四分块完备化与端点对称拆分**：将三块补全为精确的四等权划分 `A ⊔ B ⊔ C ⊔ D = range (n + 1)`，归一化 `0 ∈ A` 后拆分为同块端点（`H1`: `0, n ∈ A`）与分块端点（`H2`: `0 ∈ A, n ∈ B`）。
  2. **四路保端点 Lucas 压缩**：对所有奇素数幂因子 $n = p^e b$（$p > 2, e \ge 1, b \ge 2$）同步压缩四块，严格强于父节点两块内部压缩（在 $<500$ 的 65 个奇 `RemainingRow` 中额外排除了如 $171 = 9 \cdot 19$ 等行）。
  3. **锐化四块精确性引理与两族联合数位投影消除**：利用 $t < p$ 阈值（两块投影素数界的一半）统一消除两族无穷合数行（$n < 2000$ 内共消除 165 个奇合数行，包括新增的 $35$、$45$ 等）。

## 2. 提交前本地复核步骤
1. 克隆你的 Fork 仓库并新建分支：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a397501-R1-H2-R1-H2-R1-H1-R1
   ```
2. 复制本归约文件并运行官方审核脚本：
   ```bash
   cp /path/to/reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean
   tools/check.sh reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean
   ```
   确认输出 `"verdict": "accepted"`。

## 3. 提交 Pull Request
1. 提交并推送分支：
   ```bash
   git add reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean
   git commit -m "Add verified reduction reductions/oeis-a397501.R1.H2.R1.H2.R1.H1.R1.lean"
   git push -u origin feat/oeis-a397501-R1-H2-R1-H2-R1-H1-R1
   ```
2. 向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request，附上 `REPORT.md` 摘要与 `verdict.json`。
