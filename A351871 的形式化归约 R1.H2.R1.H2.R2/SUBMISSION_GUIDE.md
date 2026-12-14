# 官方 PR 提交指南：`reductions/oeis-a351871.R1.H2.R1.H2.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a351871`（#9，基于官方已合入的 `reductions/oeis-a351871.R1.H2.R1.lean` 开放叶节点 `H2`）
- **归约文件**：`reductions/oeis-a351871.R1.H2.R1.H2.R2.lean`（采用 `.R2` 命名避开开放 PR `#264644` 的 `.R1` 路径）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：彻底消去底序列 `b` 与有限 `gcd` 探针条件，将漂移射线证书归约为周期 Wronskian 丢番图系统 `(P, C, g, w, e)`，满足 $2^P < \prod g_i$、素因子光滑性 $p \mid e_i \implies p \mid (C/g_i)$ 及精确有理望远镜恒等式 $C = -\sum \frac{g_i e_i}{w_i w_{i+1}}$，并按 `e` 的符号分为全负与含正两类不相交情形。

## 2. 提交前本地复核与 PR 步骤
```bash
cp /path/to/reductions/oeis-a351871.R1.H2.R1.H2.R2.lean reductions/oeis-a351871.R1.H2.R1.H2.R2.lean
tools/check.sh reductions/oeis-a351871.R1.H2.R1.H2.R2.lean
```
确认输出 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
