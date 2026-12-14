# 官方 PR 提交指南：`reductions/oeis-a261308.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a261308`（#10，独立根归约 `R2`）
- **归约文件**：`reductions/oeis-a261308.R2.lean`（直接归约原命题 `OMA.S_oeis_a261308.main`，独立于 `R1` 与 `R1.H2.R2`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **零有限范围子假设**：在归约内部直接完成 $1 \le n \le 20$ 验证，并利用 $D(21)=1511$ 为素数解析证明 $a(21+i)=167-i$（$i \le 167$），完全封闭 $1 \le n \le 188$，从而所有后续零点均落在 $r \ge 188$（$P = 8r+7 \ge 1511$）的重置区间内。
  2. **重置、单位步与首次非单位减步安全性（$r \ge 135$）**：形式化证明 `reset_safe`、`unit_step_safe_pos`/`unit_step_safe_zero` 与 `first_nonunit_safe`。
  3. **模 15 势能望远镜界与锐阈值**：形式化模 15 势能函数 $F = [4,7,0,3,6,4,7,5,3,6,4,2,5,3,1]$，通过对单位步与非单位跳跃的强归纳证明 $11\cdot D(k+1) \le 59 P + 40 a(k+1) + 144$，将无条件安全阈值从 $6P$ 锐化至 $\frac{59}{11}P + O(\sqrt{P}) \approx 5.364 P$。

## 2. 提交前本地复核步骤
1. 克隆你的 Fork 仓库并新建分支：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a261308-R2
   ```
2. 将压缩包内的 `reductions/oeis-a261308.R2.lean` 复制到仓库对应路径：
   ```bash
   cp /path/to/reductions/oeis-a261308.R2.lean reductions/oeis-a261308.R2.lean
   ```
3. 运行官方审核脚本确认通过：
   ```bash
   tools/check.sh reductions/oeis-a261308.R2.lean
   ```
   确认输出 `"verdict": "accepted"` 且无报错。

## 3. 提交 Pull Request
1. 提交并推送分支：
   ```bash
   git add reductions/oeis-a261308.R2.lean
   git commit -m "Add verified root reduction reductions/oeis-a261308.R2.lean"
   git push -u origin feat/oeis-a261308-R2
   ```
2. 向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request，附上 `REPORT.md` 摘要与 `verdict.json` 审核结果。
   - **冲突说明**：本文件为独立根归约 `R2`，与现有 `R1`、`R1.H2.R2` 及开放 PR `#228231`、`#284469` 均无文件路径冲突。
