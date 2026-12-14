# 官方 PR 提交指南：`reductions/oeis-a367857.R1.H1.R1.H2.R2.lean`

## 1. 成果概览
- **题目编号**：`oeis-a367857`（#8，^n$ 二进制回文排除分支 `R1.H1.R1.H2`）
- **归约文件**：`reductions/oeis-a367857.R1.H1.R1.H2.R2.lean`（基于官方已合入的 `reductions/oeis-a367857.R1.H1.R1.lean`，采用 `.R2` 命名避开开放 PR #221988 / #222105 的 `.R1` 路径）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：8 位 2-adic 镜像律（$3^{64} \equiv 1 \pmod{256}$，比父节点紧 16 倍）、连分数位长夹逼（$84n < 53 L$ 与 $41(L-1) < 65n$）、模 9 与模 3 回文折叠整除性，以及 Lean 内核有限消除（偶指数消除 $[34, 246]$ 全部 107 项 / 奇指数消除 $[33, 459]$ 全部 214 项）。

## 2. 提交前本地复核与 PR 步骤
```bash
cp /path/to/reductions/oeis-a367857.R1.H1.R1.H2.R2.lean reductions/oeis-a367857.R1.H1.R1.H2.R2.lean
tools/check.sh reductions/oeis-a367857.R1.H1.R1.H2.R2.lean
```
确认输出 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
