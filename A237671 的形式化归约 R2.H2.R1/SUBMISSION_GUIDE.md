# 官方 PR 提交指南：`reductions/oeis-a237671.R2.H2.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a237671`（#7）
- **归约文件**：`reductions/oeis-a237671.R2.H2.R1.lean`（基于已合入的 `reductions/oeis-a237671.R2.lean` 开放叶节点 `R2.H2`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **小进制完全消除（$3 \le B \le 8$）**：构造线性时间对迭代器 `bPair B k`，形式化认证了所有 $3 \le B \le 8$ 的序列均进入周期循环且所有项严格小于 $B$（$B \in \{3, 5\}$）或 $B^2$（$B \in \{4, 6, 7, 8\}$），直接消除了全部 6 个小进制情形。
  2. **数字单调性与全列进位界（$B \ge 9$）**：证明所有满足 `R2.H2` 前提的候选对 $(x, y) = (b(B, k), b(B, k+1))$ 均满足最高位 $\le$ 最低位（$x/B^m \le x \bmod B$，$y/B^m \le y \bmod B$）、最高位之和 $\ge B$（全列强制进位）以及个位之和 $\ge B + 1$（非零余数严格进位）。
  3. **进制奇偶拆分**：将剩余的 $B \ge 9$ 情形按 $B \bmod 2$ 拆分为奇进制（`H1`）与偶进制（`H2`），并向两个分支同时附带已证数字单调性与进位强界。

## 2. 提交前本地复核步骤
1. 克隆你的 Fork 仓库并创建新分支：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a237671-R2-H2-R1
   ```
2. 将压缩包内的 `reductions/oeis-a237671.R2.H2.R1.lean` 复制到仓库对应路径：
   ```bash
   cp /path/to/reductions/oeis-a237671.R2.H2.R1.lean reductions/oeis-a237671.R2.H2.R1.lean
   ```
3. 运行官方审核脚本确认通过：
   ```bash
   tools/check.sh reductions/oeis-a237671.R2.H2.R1.lean
   ```
   确认输出 `"verdict": "accepted"` 且无错误。

## 3. 提交 Pull Request
1. 提交并推送分支：
   ```bash
   git add reductions/oeis-a237671.R2.H2.R1.lean
   git commit -m "Add verified reduction reductions/oeis-a237671.R2.H2.R1.lean"
   git push -u origin feat/oeis-a237671-R2-H2-R1
   ```
2. 向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request，附上 `REPORT.md` 摘要与 `verdict.json` 验证记录。
   - **冲突说明**：当前开放 PR `#256041` 仅涉及 `proofs/oeis-a237671.R2.H1.lean`，与本文件无路径冲突。
