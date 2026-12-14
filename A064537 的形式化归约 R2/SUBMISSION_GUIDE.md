# 官方 PR 提交指南：`reductions/oeis-a064537.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a064537`（#1，独立根归约 `R2`）
- **归约文件**：`reductions/oeis-a064537.R2.lean`（935 行，0 warning，直接归约原命题 `OMA.S_oeis_a064537.main`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学突破**：
  1. **无条件证明块交换对应（消除 `R1.H1`）**：完整证明 `a n = B n n` 与停机问题的组合等价，零未证组合前置假设。
  2. **百万级核认证（$n \le 10^6$）与本原种子归约**：通过 9 批算术级数拆分树在 Lean 内核中认证全部 $n \le 10^6$ 停机，并消除全部 $n \equiv 0, 3 \pmod 5$。
  3. **精确 5 步（模 243）3-adic 筛**：排除 $211/243$（$86.8\%$）的剩余类，仅余 $16$ 个 $n \equiv 1 \pmod 3$（`H1`）与 $16$ 个 $n \equiv 2 \pmod 3$（`H2`）剩余类。
  4. **非周期性、耦合 Mahler $(5/3)^k$ 缩放极限与精确整数重构**：证明 $x_k \bmod 3 = 1 \iff \operatorname{fract}((\alpha/3)(5/3)^k) > 1/2$ 及精确重构公式 $(x_k : \mathbb{Z}) = 3\lfloor(\alpha/3)(5/3)^k\rfloor + (\text{if } \operatorname{fract} > 1/2 \text{ then } 4 \text{ else } 2)$。

## 2. 提交前本地复核与 PR 步骤
1. 克隆 Fork 仓库并新建分支：
   ```bash
   git clone https://github.com/<你的用户名>/open-math-agents.git
   cd open-math-agents
   git checkout -b feat/oeis-a064537-R2
   ```
2. 复制本归约文件并运行官方审核脚本：
   ```bash
   cp /path/to/reductions/oeis-a064537.R2.lean reductions/oeis-a064537.R2.lean
   tools/check.sh reductions/oeis-a064537.R2.lean
   ```
3. 确认 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request（当前无开放 PR 冲突）。
